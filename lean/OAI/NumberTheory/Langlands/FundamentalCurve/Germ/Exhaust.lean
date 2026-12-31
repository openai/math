module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Lid
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Monotone approximation of lsc profiles by good profiles

Use compact finite-energy cutoff signals and finite maxima.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : UDual G → Measure ℝ} {P Q : LProfile G}
  {E : (TimeGroup G → ℝ) → ℝ≥0∞}
open Set TopologicalSpace
open scoped NNReal

private def fits (E : (TimeGroup G → ℝ) → ℝ≥0∞) (P : LProfile G) (f : Profile G) : Prop :=
  Continuous f ∧ E f.signal ≠ ∞ ∧ f.toFun ≤ P.toFun

variable (h : IsEnergy E)
include h

private lemma zero : fits E P 0 := by
  refine ⟨continuous_const, ?_, P.nonneg⟩
  simp [Profile.coe_zero, h.zero]

private lemma sup {f g : Profile G} (hf : fits E P f) (hg : fits E P g) :
    fits E P (f ⊔ g) := by
  refine ⟨hf.1.sup hg.1, ?_, sup_le hf.2.2 hg.2.2⟩
  have he := h.submodular f g _ (lt_add_one _)
  unfold energyHeight at he
  have fin := (he.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hf.2.1.lt_top⟩,
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hg.2.1.lt_top⟩⟩)).ne
  exact (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp fin).1).2

private lemma below {z : TimeGroup G} {b : ℝ} (hb : b < P z) :
    ∃ f, fits E P f ∧ b < f z := by
  rcases lt_or_ge b 0 with hn | hn
  · exact ⟨0, zero h, hn⟩
  obtain ⟨a, hl, ha⟩ := exists_between hb
  obtain ⟨d, hd, hd'⟩ := exists_between ha
  let w (x : TimeGroup G) := Real.exp (-x.1.toAdd / 2)
  let c : ℝ≥0 := ⟨a / w z, div_nonneg (hn.trans hl.le) (Real.exp_pos _).le⟩
  have e : w z * c = a := mul_div_cancel₀ a (Real.exp_pos _).ne'
  let U := {x | w x * c < d} ∩ {x | d < P x}
  have hu : IsOpen U :=
    (isOpen_lt (by unfold w; fun_prop) continuous_const).inter (P.lower.isOpen_preimage d)
  have hz : z ∈ U := ⟨e.trans_lt hd, hd'⟩
  obtain ⟨g, hg, _, cs, supp, one, nn, le, fin⟩ :=
    h.cutoff _ U isCompact_singleton hu (singleton_subset_iff.mpr hz)
  rw [nhdsSet_singleton] at one
  let f : Profile G := ⟨g, .of_continuous hg cs, nn⟩
  refine ⟨(c • f).profile, ⟨?_, ?_, fun x => ?_⟩, ?_⟩
  · exact Continuous.mul (by fun_prop) (continuous_const.mul hg)
  · rw [Profile.signal_profile, Profile.coe_smul, h.smul f.isSignal nn]
    exact ENNReal.mul_ne_top (by finiteness) fin
  · rw [Profile.profile_apply, Profile.smul_apply, ← mul_assoc]
    by_cases hx : f x = 0
    · rw [hx, mul_zero]; exact P.nonneg x
    obtain ⟨h1, h2⟩ := supp (subset_closure (show x ∈ Function.support g from hx))
    exact (mul_le_of_le_one_right (by positivity) (le x)).trans (lt_trans h1 h2).le
  · rw [Profile.profile_apply, Profile.smul_apply, show f z = 1 from one.self_of_nhds, mul_one]
    exact hl.trans_eq e.symm

variable [SecondCountableTopology G]

private lemma seq (P : LProfile G) :
    ∃ f : ℕ → Profile G, (∀ n, fits E P (f n)) ∧ Monotone f ∧
      ∀ z, Tendsto (fun n => (f n) z) atTop (𝓝 (P z)) := by
  let A := {g // fits E P g}
  let U (g : A) := {zb : TimeGroup G × ℝ | zb.2 < g.val zb.1}
  obtain ⟨s, hs, he⟩ := isOpen_iUnion_countable U
    (fun g => isOpen_lt continuous_snd (g.prop.1.comp continuous_fst))
  let zf : A := ⟨0, zero h⟩
  obtain ⟨u, hu⟩ := (hs.insert zf).exists_eq_range (insert_nonempty ..)
  let v : ℕ → A := Nat.rec zf (fun n g =>
    ⟨g.val ⊔ (u n).val, sup h g.prop (u n).prop⟩)
  let f := fun n => (v n).val
  have hm : Monotone f := monotone_nat_of_le_succ fun n => le_sup_left
  refine ⟨f, fun n => (v n).prop, hm, fun z =>
    tendsto_order.2 ⟨fun b hb => ?_, fun _ hb =>
      .of_forall fun n => lt_of_le_of_lt ((v n).prop.2.2 z) hb⟩⟩
  obtain ⟨g, hg, hb⟩ := below h hb
  have hin : (z, b) ∈ ⋃ i ∈ s, U i := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨g, hg⟩, hb⟩
  obtain ⟨i, hi, hb⟩ := mem_iUnion₂.mp hin
  obtain ⟨n, rfl⟩ : i ∈ range u := hu ▸ (mem_insert_of_mem _ hi)
  filter_upwards [eventually_ge_atTop (n + 1)] with k hk
  have hn : (u n).val ≤ f (n + 1) := le_sup_right
  exact lt_of_lt_of_le hb (hn.trans (hm hk) z)

omit h [SecondCountableTopology G] in
lemma stop_compact (hc : HasCompactSupport P.toFun) :
    ∀ᶠ T in atTop, stop P T = P := by
  obtain ⟨a, ha⟩ := hc.bddAbove_image
    (show Continuous (fun z : TimeGroup G => |z.1.toAdd|) by fun_prop).continuousOn
  filter_upwards [eventually_gt_atTop a] with T ht
  ext z; rw [stop_apply]; split
  · rfl
  next hz =>
    by_contra h
    exact hz (lt_of_le_of_lt
      (ha ⟨z, subset_closure (show z ∈ Function.support P from Ne.symm h), rfl⟩) ht)

/-- Exhaust every nonnegative lsc profile pointwise by good profiles. -/
theorem exhaust (hs : WaveSpectrum M)
    (he : ∀ g : Profile G, E g = spectralEnergy M (fun z => g z)) (P : LProfile G) :
    ∃ f : ℕ → LProfile G, Monotone f ∧ (∀ z, Tendsto (fun n => (f n) z) atTop (𝓝 (P z))) ∧
      ∀ n, Good M (f n) := by
  obtain ⟨g, hg, hm, hc⟩ := seq h P
  let f := fun n => LProfile.ofProfile (g n) (hg n).1.lowerSemicontinuous
  refine ⟨f, fun _ _ ht => hm ht, hc, fun n =>
    Good.stopped_energy hs ?_ (stop_compact (g n).hasCompactSupport)⟩
  have e : (f n).csig = (fun z => ((g n).signal z : ℂ)) := by
    ext; simp [LProfile.csig, LProfile.signal, f, scale, Real.exp_half]
  rw [e, ← he]
  exact (hg n).2.1

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
