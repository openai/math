module

public import OAI.Analysis.Langlands.Bill
import OAI.LinearAlgebra.Langlands.LinearChoice
import OAI.Analysis.Langlands.LinearLimit
import OAI.Analysis.Langlands.Density

/-!
# Weak-* means

Taking a weak-* ultralimit in L∞ against integrable tests. More
generally, one can start with not-necessarily-measurable bounded functions
and, for each stage, a pre-agreed bill for integrating those against tests.

We give an everywhere linear operator. Its output is always measurable,
and testing against integrable functions identifies it a.e. for bounded
input.

* `weakMean U b`: operator
* `WeakMean.Bdd U μ`: boundedness
* `WeakMean.Weak U b F f`: f captures the weak limit of F
* `WeakMean.weak`: given boundedness, the output captures the limit
* `WeakMean.tendsto`: version with ordinary integrals
-/

public section

namespace OAI.Analysis.Langlands

open Filter MeasureTheory
open scoped Topology

variable {Ω I : Type*} [MeasurableSpace Ω]

namespace WeakMean

open LinearAlgebra.Langlands

variable (U : Ultrafilter I)

@[expose] def Bdd (μ : Measure Ω) (F : I → Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter I), ∀ᵐ x ∂μ, |F i x| ≤ C

variable {μ : Measure Ω} (b : I → Bill μ)

/-- Characterization by tests. -/
structure Weak (F : I → Ω → ℝ) (f : Ω → ℝ) : Prop where
  integrable {t} (ht : Integrable t μ) : Integrable (f * t) μ
  tendsto {t} (ht : Integrable t μ) :
    Tendsto (fun i => b i (F i * t)) (U : Filter I) (𝓝 (∫ x, (f * t) x ∂μ))

variable {U b} {F G : I → Ω → ℝ} {f g : Ω → ℝ} {C : ℝ}

theorem Weak.add (p : Weak U b F f) (q : Weak U b G g) :
    Weak U b (F + G) (f + g) := by
  constructor
  · intro t ht
    rw [add_mul]
    exact (p.integrable ht).add (q.integrable ht)
  · intro t ht
    simpa only [Pi.add_apply, add_mul, map_add,
      integral_add (p.integrable ht) (q.integrable ht)] using
      (p.tendsto ht).add (q.tendsto ht)

theorem Weak.smul (p : Weak U b F f) (c : ℝ) :
    Weak U b (c • F) (c • f) := by
  constructor
  · intro t ht
    rw [smul_mul_assoc]
    exact (p.integrable ht).const_mul c
  · intro t ht
    simpa only [Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul,
      integral_const_mul] using (p.tendsto ht).const_mul c

theorem Weak.neg (p : Weak U b F f) : Weak U b (-F) (-f) := by simpa using p.smul (-1)

theorem Weak.sub (p : Weak U b F f) (q : Weak U b G g) : Weak U b (F - G) (f - g) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

theorem weak_const (hi : ∀ t, Integrable t μ → Integrable (f * t) μ) :
    Weak U b (fun _ => f) f :=
  ⟨hi _, fun ht => by simp only [Bill.integral _ (hi _ ht)]; exact tendsto_const_nhds⟩

theorem weak_num (c : ℝ) : Weak U b (fun _ _ => c) (fun _ => c) :=
  weak_const fun _ ht => ht.const_mul c

theorem Weak.tendsto_integral (p : Weak U b F f) {t} (ht : Integrable t μ)
    (hi : ∀ᶠ i in (U : Filter I), Integrable (F i * t) μ) :
    Tendsto (fun i => ∫ x, F i x * t x ∂μ) (U : Filter I) (𝓝 (∫ x, f x * t x ∂μ)) :=
  (p.tendsto ht).congr' (hi.mono fun i h => (b i).integral h)

theorem Bdd.add (h : Bdd U μ F) (k : Bdd U μ G) : Bdd U μ (F + G) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, k⟩ := k
  refine ⟨C + D, ?_⟩
  filter_upwards [h, k] with i a c
  filter_upwards [a, c] with x p q using (abs_add_le ..).trans (add_le_add p q)

theorem Bdd.neg (h : Bdd U μ F) : Bdd U μ (-F) := by
  simpa only [Bdd, Pi.neg_apply, abs_neg] using h

theorem Bdd.sub (h : Bdd U μ F) (k : Bdd U μ G) : Bdd U μ (F - G) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Bdd.funded (h : Bdd U μ F) {t} (ht : Integrable t μ) :
    ∀ᶠ i in (U : Filter I), Funded μ (F i * t) := by
  obtain ⟨C, h⟩ := h
  filter_upwards [h] with i hi
  exact ⟨_, ht.abs.const_mul C, hi.mono fun _ p =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right p (abs_nonneg _))⟩


variable [SigmaFinite μ]

theorem Weak.nonneg (p : Weak U b F f) (hf : Bdd U μ F)
    (h : ∀ᶠ i in (U : Filter I), ∀ᵐ x ∂μ, 0 ≤ F i x) : 0 ≤ᵐ[μ] f := by
  apply ae_nonneg_of_test
  intro t ht ht0
  refine ⟨p.integrable ht, ge_of_tendsto (p.tendsto ht) ?_⟩
  filter_upwards [h, hf.funded ht] with i hi hf'
  exact (b i).nonneg hf' (hi.mono fun _ h => mul_nonneg h (ht0 _))

theorem Weak.mono (p : Weak U b F f) (q : Weak U b G g)
    (hfg : Bdd U μ (G - F)) (h : ∀ᶠ i in (U : Filter I), F i ≤ᵐ[μ] G i) :
    f ≤ᵐ[μ] g :=
  ((q.sub p).nonneg hfg (h.mono fun _ hi => hi.mono fun _ => sub_nonneg.mpr)).mono
    fun _ => sub_nonneg.mp

theorem Weak.congr (p : Weak U b F f) (q : Weak U b G g)
    (h : ∀ᶠ i in (U : Filter I), F i =ᵐ[μ] G i) : f =ᵐ[μ] g := by
  have hfg : Bdd U μ (F - G) :=
    ⟨0, h.mono fun i hi => hi.mono fun x hx => by simp [hx]⟩
  exact ((q.mono p hfg (h.mono fun _ hh => hh.ge)).antisymm
    (p.mono q (by simpa using hfg.neg) (h.mono fun _ hh => hh.le))).symm

variable (U b)

private theorem exists_weak (hf : Bdd U μ F) :
    ∃ f, Measurable f ∧ Weak U b F f := by
  obtain ⟨C, hC⟩ := hf
  let T : (Ω → ℝ) →ₗ[ℝ] (I → ℝ) := {
    toFun := fun t i => b i (F i * t)
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp }
  let L := (linearLimit U).comp T
  have hT (t) (ht : Integrable t μ) :
      ∀ᶠ i in (U : Filter I), |T t i| ≤ |C| * ∫ x, |t x| ∂μ := by
    filter_upwards [hC] with i h
    rw [← integral_const_mul, ← (b i).integral (ht.abs.const_mul _)]
    apply (b i).abs_le (Funded.of_integrable (ht.abs.const_mul _))
    exact h.mono fun _ hx => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _))
  have hl (t) (ht : Integrable t μ) :
      |L t| ≤ |C| * ∫ x, |t x| ∂μ :=
    le_of_tendsto (linearLimit_tendsto (hT _ ht)).abs (hT _ ht)
  obtain ⟨g, gm, hg⟩ := exists_scalar_density (abs_nonneg _) hl
  exact ⟨g, gm, ⟨fun ht => (hg _ ht).1, fun {t} ht =>
    (hg t ht).2 ▸ (linearLimit_tendsto (hT t ht) : Tendsto _ _ (𝓝 (L t)))⟩⟩

private theorem choice :
    ∃ T : (I → Ω → ℝ) →ₗ[ℝ] (Ω → ℝ),
      (∀ F, Measurable (T F)) ∧ ∀ F, Bdd U μ F → Weak U b F (T F) := by
  obtain ⟨T, h, k⟩ := linear_choice ℝ (fun F f => Measurable f ∧ Weak U b F f)
    ⟨measurable_const, weak_num 0⟩
    (fun p q => ⟨p.1.add q.1, p.2.add q.2⟩)
    (fun c _ _ p => ⟨measurable_const.smul p.1, p.2.smul c⟩)
  exact ⟨T, fun F => (k F).choose_spec.1,
    fun F hF => (h F _ (exists_weak U b hF).choose_spec).2⟩

end WeakMean

variable {μ : Measure Ω} [SigmaFinite μ]
variable (U : Ultrafilter I) (b : I → Bill μ)

/-- A linear choice of weak-* means. -/
noncomputable def weakMean : (I → Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
  (WeakMean.choice U b).choose

namespace WeakMean

theorem measurable (F) : Measurable (weakMean U b F) := (choice U b).choose_spec.1 F

variable {U} {F G : I → Ω → ℝ}

theorem weak (h : Bdd U μ F) : Weak U b F (weakMean U b F) :=
  (choice U b).choose_spec.2 _ h

theorem nonneg (h : Bdd U μ F)
    (h' : ∀ᶠ i in (U : Filter I), ∀ᵐ x ∂μ, 0 ≤ F i x) :
    0 ≤ᵐ[μ] weakMean U b F :=
  (weak b h).nonneg h h'


theorem mono_diff (h : Bdd U μ (G - F))
    (h' : ∀ᶠ i in (U : Filter I), F i ≤ᵐ[μ] G i) :
    weakMean U b F ≤ᵐ[μ] weakMean U b G := by
  have hh := nonneg b h (h'.mono fun _ hi => hi.mono fun _ => sub_nonneg.mpr)
  rw [map_sub] at hh
  exact hh.mono fun _ => sub_nonneg.mp

theorem mono (hf : Bdd U μ F) (hg : Bdd U μ G)
    (h : ∀ᶠ i in (U : Filter I), F i ≤ᵐ[μ] G i) :
    weakMean U b F ≤ᵐ[μ] weakMean U b G :=
  mono_diff b (hg.sub hf) h

theorem abs_le {C} (h : ∀ᶠ i in (U : Filter I), ∀ᵐ x ∂μ, |F i x| ≤ C) :
    ∀ᵐ x ∂μ, |weakMean U b F x| ≤ C := by
  have hf : Bdd U μ F := ⟨C, h⟩
  have hc : Bdd U μ (fun _ _ => C) :=
    ⟨|C|, Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl⟩
  have hp := (weak b hf).mono (weak_num C) (hc.sub hf)
    (h.mono fun _ hi => hi.mono fun _ h => (abs_le'.mp h).1)
  have hn := (weak b hf).neg.mono (weak_num C) (hc.sub hf.neg)
    (h.mono fun _ hi => hi.mono fun _ h => (abs_le'.mp h).2)
  filter_upwards [hp, hn] with x h₁ h₂ using abs_le'.mpr ⟨h₁, h₂⟩

theorem tendsto (hf : Bdd U μ F)
    (hm : ∀ᶠ i in (U : Filter I), AEMeasurable (F i) μ)
    {t} (ht : Integrable t μ) :
    Tendsto (fun i => ∫ x, F i x * t x ∂μ) (U : Filter I)
      (𝓝 (∫ x, weakMean U b F x * t x ∂μ)) := by
  refine (weak b hf).tendsto_integral ht ?_
  filter_upwards [hf.funded ht, hm] with i hi hm'
  obtain ⟨g, hg, h⟩ := hi
  exact hg.mono' (hm'.aestronglyMeasurable.mul ht.aestronglyMeasurable) h

end WeakMean
end OAI.Analysis.Langlands
