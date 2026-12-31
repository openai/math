module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Variation
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Motion levels and transfer of cost

Here σ dominates the starting probability m (but has the same null events);
ν is the adjusted probability in a pressure variation for σ.
From motion measurability of the bid target f under ν,
show positivity of the density of ν against σ (and motion measurability),
up to σ-null sets. Thus we can transfer costs.
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open Filter MeasureTheory
open scoped ENNReal

variable {Ω G : Type} [M : MeasurableSpace Ω] [MeasurableSpace G] {g : Ω → G}
variable {m σ ν : Measure Ω}

private lemma representative {f : Ω → ℝ} (lt : ∀ᵐ ω ∂ν, f ω < 1)
    (levels : ∀ t, ∃ s : Set G, MeasurableSet s ∧ {ω | t < f ω} =ᵐ[ν] g ⁻¹' s) :
    ∃ u : G → ℝ, Measurable u ∧ f =ᵐ[ν] u ∘ g := by
  classical
  choose s hs k using (fun q : ℚ => levels q)
  let p (q : ℚ) x : ℝ := if x ∈ s q then 1 else (q : ℝ)
  refine ⟨fun x => ⨅ q, p q x,
    Measurable.iInf fun q => measurable_const.ite (hs q) measurable_const, ?_⟩
  filter_upwards [lt, ae_all_iff.mpr k] with ω ltω h
  have e q : g ω ∈ s q ↔ (q : ℝ) < f ω := iff_of_eq (h q).symm
  have low q : f ω ≤ p q (g ω) := by
    unfold p; split
    · exact ltω.le
    · exact le_of_not_gt (mt (e q).mpr (by assumption))
  change f ω = ⨅ q, p q (g ω)
  refine le_antisymm (le_ciInf low) ?_
  by_contra! lt'
  obtain ⟨q, l, r⟩ := exists_rat_btwn lt'
  have eq : p q (g ω) = q := ite_eq_right (mt (e q).mp l.not_gt)
  apply r.not_ge
  exact (ciInf_le (by use f ω; rintro _ ⟨j, rfl⟩; exact low j) q).trans_eq eq

variable [IsFiniteMeasure σ]

/-- The density is positive and motion measurable. -/
private lemma motion {f x : H σ} {r}
    (le : m ≤ σ) (ac : σ ≪ m)
    (k : Meter x ν r) (balance : x = ones σ - f)
    (test : (∫ ω, f ω ∂m) ≤ 0) (t : Tilt ν f)
    (hg : Measurable g) (law : ν.map g = m.map g)
    (levels : ∀ t, ∃ s : Set G, MeasurableSet s ∧ {ω | t < f ω} =ᵐ[ν] g ⁻¹' s) :
    (∀ᵐ ω ∂σ, 0 < x ω) ∧
    AEStronglyMeasurable[MeasurableSpace.comap g inferInstance] (fun ω => x ω) σ := by
  have eq : (fun ω => x ω) =ᵐ[σ] fun ω => 1 - f ω := by
    rw [balance]
    exact (Lp.coeFn_sub ..).trans (ones_val.sub (.refl _ _))
  have lt : ∀ᵐ ω ∂ν, f ω < 1 := by
    filter_upwards [k.positive, k.ac.ae_le eq] with ω h e
    exact sub_pos.mp (h.trans_eq e)
  obtain ⟨u, hu, e⟩ := representative lt levels
  have hi : ∀ᵐ ω ∂m, u (g ω) < 1 := by
    rw [← ae_map_iff hg.aemeasurable
      (measurableSet_lt hu (measurable_const (a := (1 : ℝ)))), ← law,
      ae_map_iff hg.aemeasurable (measurableSet_lt hu measurable_const)]
    filter_upwards [lt, e] with ω h v
    exact lt_of_eq_of_lt v.symm h
  have low : u ∘ g ≤ᵐ[m] f := by
    have a := Measure.absolutelyContinuous_of_le le
    filter_upwards [hi, a.ae_le (k.recover e), a.ae_le eq] with ω h k' v
    rcases lt_or_ge (f ω) 1 with w | w
    · exact (k' ((sub_pos.mpr w).trans_eq v.symm)).ge
    · exact h.le.trans w
  have intU : Integrable (u ∘ g) m := by
    rw [← integrable_map_measure hu.aestronglyMeasurable hg.aemeasurable, ← law,
      integrable_map_measure hu.aestronglyMeasurable hg.aemeasurable]
    exact t.integrable.congr e
  have mean : ∫ ω, u (g ω) ∂m = 0 := by
    rw [← integral_map hg.aemeasurable hu.aestronglyMeasurable, ← law,
      integral_map hg.aemeasurable hu.aestronglyMeasurable]
    exact (integral_congr_ae e.symm).trans t.mean
  have intF := (int f).mono_measure le
  have same : u ∘ g =ᵐ[σ] f :=
    ac.ae_le ((integral_eq_iff_of_ae_le intU intF low).mp
      (le_antisymm (integral_mono_ae intU intF low) (test.trans_eq mean.symm)))
  have v : (fun ω => 1 - u (g ω)) =ᵐ[σ] x :=
    ((EventuallyEq.refl _ _).sub same).trans eq.symm
  refine ⟨?_, ⟨_, ?_, v.symm⟩⟩
  · filter_upwards [v, ac.ae_le hi] with ω w h
    exact (sub_pos.mpr h).trans_eq w
  · have cg : Measurable[MeasurableSpace.comap g inferInstance] g := fun s hs => ⟨s, hs, rfl⟩
    exact (measurable_const.sub (hu.comp cg)).stronglyMeasurable

private lemma unpaid {Z : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (i : Integrable Z m) (w : (∫ ω in s, Z ω ∂m) ≤ 0)
    (h : ∀ ω ∈ s, 0 < Z ω) : m s = 0 := by
  have nn : 0 ≤ᵐ[m.restrict s] Z :=
    (ae_restrict_mem hs).mono fun _ e => (h _ e).le
  have v := (setIntegral_pos_iff_support_of_nonneg_ae nn
    i.integrableOn).not.mp (not_lt.mpr w)
  have sub : s ⊆ Function.support Z := fun _ e => (h _ e).ne'
  simpa [Set.inter_eq_right.mpr sub] using v

private lemma cond_nonpos {Y : Ω → ℝ} (i : Integrable Y σ)
    {l : MeasurableSpace Ω} (hl : l ≤ M)
    (h : ∀ s, MeasurableSet[l] s → (∫ ω in s, Y ω ∂σ) ≤ 0) :
    σ[Y | l] ≤ᵐ[σ] 0 := by
  let Z := σ[Y | l]
  let s := {ω | 0 < Z ω}
  have hs : MeasurableSet[l] s :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have w : (∫ ω in s, Z ω ∂σ) ≤ 0 := (setIntegral_condExp hl i hs).le.trans (h s hs)
  apply ae_iff.mpr
  simpa [s, Z] using unpaid (M := M) (hl s hs) integrable_condExp w (fun _ h => h)

omit [IsFiniteMeasure σ] in
private lemma reads_set {x : H σ} {r} (k : Meter x ν r)
    {Y : Ω → ℝ} (hY : MemLp Y 2 σ) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω in s, Y ω ∂ν = r * ∫ ω in s, x ω * Y ω ∂σ := by
  have e := (hY.indicator hs).coeFn_toLp
  rw [← integral_indicator hs, integral_congr_ae (k.ac.ae_le e.symm), k.reads, inner_eq,
    ← integral_indicator hs]
  congr 1
  exact integral_congr_ae (e.mono fun ω h => by
    by_cases hw : ω ∈ s <;> simp [h, hw])

lemma transfer {f : H σ} {r}
    (le : m ≤ σ) (ac : σ ≪ m) (k : Meter (ones σ - f) ν r)
    (test : (∫ ω, f ω ∂m) ≤ 0) (t : Tilt ν f)
    (hg : Measurable g) (law : ν.map g = m.map g)
    (levels : ∀ t, ∃ s : Set G, MeasurableSet s ∧ {ω | t < f ω} =ᵐ[ν] g ⁻¹' s)
    {Y : Ω → ℝ} (hY : MemLp Y 2 σ)
    (cost : ∀ s, MeasurableSet s → (∫ ω in g ⁻¹' s, Y ω ∂ν) ≤ 0) :
    ∫ ω, Y ω ∂σ ≤ 0 := by
  obtain ⟨pos, meas⟩ := motion le ac k rfl test t hg law levels
  let x := ones σ - f
  have i := (Lp.memLp x).integrable_mul hY
  have h := cond_nonpos i hg.comap_le (by
    rintro _ ⟨s, hs, rfl⟩
    exact nonpos_of_mul_nonpos_right ((reads_set k hY (hg hs)).ge.trans (cost s hs)) k.pos)
  have e := condExp_mul_of_aestronglyMeasurable_left meas i (hY.integrable (by norm_num))
  rw [← integral_condExp hg.comap_le]
  exact integral_nonpos_of_ae (by
    filter_upwards [h, pos, e] with ω h p v
    exact nonpos_of_mul_nonpos_right (v.ge.trans h) p)

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

lemma at_point [IsFiniteMeasure m] {Y : Ω → ℝ} (hc : Continuous Y)
    (h : ∀ σ : Measure Ω, [IsFiniteMeasure σ] → m ≤ σ → σ ≪ m → ∫ ω, Y ω ∂σ ≤ 0)
    {ω} (hω : ω ∈ m.support) : Y ω ≤ 0 := by
  have i (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable Y μ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change ω ∈ {w | Y w ≤ 0}
  rw [← (isClosed_le hc (continuous_const (y := (0 : ℝ)))).closure_eq]
  apply mem_closure_iff.mpr
  intro s op mem
  have mass := (Measure.mem_support_iff_forall _).mp hω s (op.mem_nhds mem)
  have le : ∫ ω in s, Y ω ∂m ≤ 0 := by
    have l : Tendsto (fun r => -(∫ ω, Y ω ∂m) / r) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine ge_of_tendsto l ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    apply (le_div_iff₀' hr).mpr
    let c : NNReal := ⟨r, hr.le⟩
    have e := h (m + c • m.restrict s) (Measure.le_add_right le_rfl) (.add_left .rfl
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left c))
    rw [integral_add_measure (i _) (i _), integral_smul_nnreal_measure] at e
    exact (add_le_add_iff_left _).mp (e.trans_eq (add_neg_cancel _).symm)
  by_contra hn
  have lt (w) (hw : w ∈ s) : 0 < Y w :=
    lt_of_not_ge (fun h => hn ⟨w, hw, h⟩)
  exact mass.ne' (unpaid op.measurableSet (i _) le lt)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
