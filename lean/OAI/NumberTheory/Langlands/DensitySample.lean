module

public import OAI.NumberTheory.Langlands.PrimeDensity
public import OAI.NumberTheory.Langlands.FRep.Sparse
import OAI.NumberTheory.Langlands.SparseBasic
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Samples from density one

An `o(x/log x)` bound for the exceptional rational primes suffices.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology Real Asymptotics

variable {F : Type} [Field F] [NumberField F]
variable {S T : Set (FinPlace F)} {u : ℕ → ℝ}

private def allowed (S : Set (FinPlace F)) : Set Nat.Primes :=
  {p | ∀ v, v.p = p → v.q = p.val → v ∈ S}

private lemma card_bound (S : Set (FinPlace F)) (t R : ℝ) :
    (missingWindow S t R).card ≤
      (PrimeDensity.missed (allowed S) (exp (t + R))).ncard * Module.finrank ℚ F := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (PrimeDensity.missed_finite _ _)]
  refine le_trans (Finset.card_le_card (t := Finset.biUnion
    (PrimeDensity.missed_finite (allowed S) (exp (t + R))).toFinset
    (FinPlace.placesOver F)) ?_) ?_
  · intro v hv
    obtain ⟨hw, hd, hs⟩ := mem_missingWindow.mp hv
    refine Finset.mem_biUnion.mpr ⟨v.p, (Set.Finite.mem_toFinset _).mpr ⟨?_, ?_⟩, by simp⟩
    · rw [← hd]
      have hp : 0 < (v.q : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt v.one_lt_q)
      exact (log_le_iff_le_exp hp).mp hw.2
    · exact fun h => hs (h v rfl hd)
  · exact Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => FinPlace.card_placesOver_le ..

private lemma bound (S : Set (FinPlace F)) (t R : ℝ) (ht : 0 < t + R) :
    missingMass S t R ≤
      ((PrimeDensity.missed (allowed S) (exp (t + R))).ncard /
        (exp (t + R) / log (exp (t + R)))) * (Module.finrank ℚ F * exp (2 * R)) := by
  rw [missingMass_eq_sum, log_exp]
  calc
    _ ≤ ∑ _ ∈ missingWindow S t R, (t + R) / exp (t - R) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hw := (mem_missingWindow.mp hv).1
      have hp : 0 < (v.q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt v.one_lt_q
      exact div_le_div₀ ht.le hw.2 (exp_pos _) ((le_log_iff_exp_le hp).mp hw.1)
    _ ≤ ((PrimeDensity.missed (allowed S) (exp (t + R))).ncard *
        (Module.finrank ℚ F : ℝ)) * ((t + R) / exp (t - R)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_bound S t R
    _ = _ := by
      rw [show t - R = (t + R) - 2 * R by ring, exp_sub, div_div_eq_mul_div,
        div_div_eq_mul_div]
      ring

lemma tendsto_missingMass (h : S ∈ primeDensityPlaces F) (R : ℝ) :
    Tendsto (fun t => missingMass S t R) atTop (𝓝 0) := by
  have h' : allowed S ∈ primeDensity := eventually_primeDensityPlaces_iff.mp h
  have hl := ((mem_primeDensity_iff.mp h').tendsto_div_nhds_zero.comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop R tendsto_id))).mul_const
      ((Module.finrank ℚ F : ℝ) * exp (2 * R))
  rw [zero_mul] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => missingMass_nonneg ..) ?_ hl
  filter_upwards [eventually_gt_atTop (-R)] with t ht
  exact bound S t R (neg_lt_iff_pos_add.mp ht)

lemma SampleSet.of_primeDensity (h : S ∈ primeDensityPlaces F)
    (hd : ∀ v ∈ S, v.q = v.p.val) (hu : Tendsto u atTop atTop) : SampleSet S u :=
  ⟨hd, hu, fun R _ => (tendsto_missingMass h R).comp hu⟩

lemma SampleSet.exists_of_primeDensity (hu : Tendsto u atTop atTop) {P : FinPlace F → Prop}
    (h : ∀ᶠ v in primeDensityPlaces F, P v) :
    ∃ S, SampleSet S u ∧ ∀ v ∈ S, P v :=
  ⟨{v | v.q = v.p.val ∧ P v},
    .of_primeDensity ((eventually_degreeOne.filter_mono primeDensityPlaces_le_degreeOne).and h)
      (fun _ hv => hv.1) hu, fun _ hv => hv.2⟩

lemma SampleSet.inter_primeDensity (h : SampleSet S u) (h' : T ∈ primeDensityPlaces F) :
    SampleSet (S ∩ T) u := by
  obtain ⟨T', hs, ht⟩ := SampleSet.exists_of_primeDensity h.tendsto (P := (· ∈ T)) h'
  exact (h.inter hs).mono (fun _ hv => h.degree _ hv.1)
    (Eventually.of_forall fun _ hv => ⟨hv.1, ht _ hv.2⟩)

namespace FRep

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

lemma SparseSameTrace.of_primeDensity (h : ∀ᶠ v in primeDensityPlaces F,
    ∃ t, X.aFrobTrace v = ι t ∧ Y.aFrobTrace v = ι' t) : X.SparseSameTrace ι Y ι' :=
  let ⟨_, hs, ht⟩ := SampleSet.exists_of_primeDensity tendsto_natCast_atTop_atTop h
  ⟨_, _, hs, ht⟩

lemma SparseArithmeticBound.of_primeDensity
    (hE : FiniteDimensional ℚ E) (hβ : 0 ≤ β) (hs : S ∈ primeDensityPlaces F)
    (m : FinPlace F → ℕ)
    (hm : (fun v => log (m v)) =o[cofinite ⊓ 𝓟 S] (fun v => log v.q))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ v in primeDensityPlaces F, 0 < m v ∧
      ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m v * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) :
    X.SparseArithmeticBound ι E β :=
  let ⟨_, hs', ht⟩ := SampleSet.exists_of_primeDensity tendsto_natCast_atTop_atTop
    (h.and (show ∀ᶠ v in primeDensityPlaces F, v ∈ S from hs))
  ⟨hE, hβ, _, _, hs', Nat.mono_cast, natCast_sample_gap, m,
    hm.mono (inf_le_inf_left _ (principal_mono.mpr fun v hv => (ht v hv).2)),
    C, hC, fun v hv => (ht v hv).1⟩

lemma SparseArithmeticBound.of_primeDensity_const
    (hE : FiniteDimensional ℚ E) (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ v in primeDensityPlaces F,
      ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) :
    X.SparseArithmeticBound ι E β :=
  .of_primeDensity hE hβ univ_mem (fun _ => m) (isLittleO_log_const m) hC
    (h.mono fun _ hv => ⟨hm, hv⟩)

end FRep

end OAI.NumberTheory.Langlands
