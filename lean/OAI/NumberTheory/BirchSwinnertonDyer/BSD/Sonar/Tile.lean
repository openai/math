module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase

/-!
# Tiles and Lp bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

/-- Unit-interval measure. -/
def tile (a : ℝ) : Measure ℝ := volume.restrict (Set.Ioc a (a+1))

instance (a : ℝ) : IsProbabilityMeasure (tile a) := by
  constructor
  simp [tile]

lemma tile_mem (a : ℝ) : ∀ᵐ y ∂tile a, y ∈ Set.Ioc a (a+1) :=
  ae_restrict_mem measurableSet_Ioc

variable {α E F : Type} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {ν : Measure α} {f : α → E} {p : ℕ} {C D : ℝ}

/-- Convenient Lp estimate, including membership and sign. -/
structure Pays (ν : Measure α) (p : ℕ) (f : α → E) (C : ℝ) : Prop where
  pos : p ≠ 0
  nonneg : 0 ≤ C
  meas : AEStronglyMeasurable f ν
  le : eLpNorm f p ν ≤ ENNReal.ofReal C


lemma Pays.one_le (h : Pays ν p f C) : 1 ≤ (p : ℝ≥0∞) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.pos

lemma Pays.mem (h : Pays ν p f C) : MemLp f p ν :=
  h.le.trans_lt ENNReal.ofReal_lt_top

lemma pays_mem (hp : p ≠ 0) (hf : MemLp f p ν) : ∃ C, Pays ν p f C :=
  ⟨_, hp, ENNReal.toReal_nonneg, hf.aestronglyMeasurable, (ENNReal.ofReal_toReal hf.ne).ge⟩

lemma Pays.weaken (h : Pays ν p f C) (hd : C ≤ D) : Pays ν p f D :=
  ⟨h.pos, h.nonneg.trans hd, h.meas, h.le.trans (ENNReal.ofReal_le_ofReal hd)⟩

lemma Pays.mono (h : Pays ν p f C) {g : α → F} (hg : AEStronglyMeasurable g ν)
    (he : ∀ᵐ x ∂ν, ‖g x‖ ≤ ‖f x‖) : Pays ν p g C :=
  ⟨h.pos, h.nonneg, hg, (eLpNorm_mono_ae hg he).trans h.le⟩

lemma Pays.congr (h : Pays ν p f C) {g : α → E} (he : f =ᵐ[ν] g) : Pays ν p g C := by
  exact h.mono (h.meas.congr he) (he.mono fun x hx => (congrArg norm hx).ge)

lemma Pays.neg (h : Pays ν p f C) : Pays ν p (fun x => -f x) C :=
  h.mono h.meas.neg (by simp)

lemma Pays.norm (h : Pays ν p f C) : Pays ν p (fun x => ‖f x‖) C :=
  h.mono h.meas.norm (by simp)

lemma Pays.add (h : Pays ν p f C) {g : α → E} (k : Pays ν p g D) :
    Pays ν p (fun x => f x + g x) (C+D) := by
  refine ⟨h.pos, add_nonneg h.nonneg k.nonneg, h.meas.add k.meas, ?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_add_le h.one_le).trans (add_le_add h.le k.le)

lemma pays_zero (hp : p ≠ 0) : Pays ν p (fun _ => (0:E)) 0 :=
  ⟨hp, le_rfl, aestronglyMeasurable_const, by simp⟩

lemma pays_bound [IsProbabilityMeasure ν] (hp : p ≠ 0) (hf : AEStronglyMeasurable f ν)
    (he : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) : Pays ν p f C := by
  obtain ⟨x,hx⟩ := he.exists
  have hc : 0 ≤ C := (norm_nonneg _).trans hx
  refine ⟨hp, hc, hf, (eLpNorm_mono_ae (g := fun _ => C) hf
    (by simpa [abs_of_nonneg hc] using he)).trans ?_⟩
  rw [eLpNorm_const _ (by simp [hp]) (NeZero.ne _)]
  simp [Real.enorm_of_nonneg hc]

lemma Pays.comp (h : Pays ν p f C) {β : Type} [MeasurableSpace β]
    {τ : Measure β} {g : β → α} (hg : MeasurePreserving g τ ν) :
    Pays τ p (fun y => f (g y)) C :=
  ⟨h.pos, h.nonneg, h.meas.comp_measurePreserving hg,
   (eLpNorm_comp_measurePreserving h.meas hg).le.trans h.le⟩

lemma Pays.lower [IsProbabilityMeasure ν] (h : Pays ν p f C) {q : ℕ}
    (hq : q ≠ 0) (hqp : q ≤ p) : Pays ν q f C :=
  ⟨hq, h.nonneg, h.meas, (eLpNorm_le_eLpNorm_of_exponent_le
    (by exact_mod_cast hqp)).trans h.le⟩

lemma Pays.one [IsProbabilityMeasure ν] (h : Pays ν p f C) : Pays ν 1 f C :=
  h.lower one_ne_zero (Nat.one_le_iff_ne_zero.mpr h.pos)

private lemma via_pow (hp : p ≠ 0) (hC : 0 ≤ C)
    (hf : Integrable (fun x => ‖f x‖^p) ν) :
    eLpNorm' f p ν ≤ ENNReal.ofReal C ↔ (∫ x, ‖f x‖^p ∂ν) ≤ C^p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg hC _),
    ofReal_integral_eq_lintegral_ofReal hf (.of_forall <| fun x => pow_nonneg (norm_nonneg _) _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_pow hC]
  have e := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := ν) (f := f)
    (show 0 < (p : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hp)
  simp only [ENNReal.rpow_natCast] at e
  rw [e, ENNReal.pow_le_pow_left_iff hp]

private lemma eLpNorm_nat_eq (hp : p ≠ 0) (hf : AEStronglyMeasurable f ν) :
    eLpNorm f p ν = eLpNorm' f p ν := by
  rw [eLpNorm_eq_eLpNorm' (by simp [hp]) (by simp) hf, ENNReal.toReal_natCast]

lemma pays_of_moment (hp : p ≠ 0) (hC : 0 ≤ C) (hf : AEStronglyMeasurable f ν)
    (hi : Integrable (fun x => ‖f x‖^p) ν) (hle : (∫ x, ‖f x‖^p ∂ν) ≤ C^p) :
    Pays ν p f C :=
  ⟨hp, hC, hf, (eLpNorm_nat_eq hp hf).le.trans ((via_pow hp hC hi).mpr hle)⟩

lemma Pays.imoment (h : Pays ν p f C) : Integrable (fun x => ‖f x‖^p) ν :=
  h.mem.integrable_norm_pow h.pos

lemma Pays.moment (h : Pays ν p f C) : (∫ x, ‖f x‖^p ∂ν) ≤ C^p :=
  (via_pow h.pos h.nonneg h.imoment).mp ((eLpNorm_nat_eq h.pos h.meas).ge.trans h.le)

lemma Pays.int (h : Pays ν 1 f C) : Integrable f ν :=
  memLp_one_iff_integrable.mp (by simpa using h.mem)

lemma Pays.cost (h : Pays ν 1 f C) : (∫ x, ‖f x‖ ∂ν) ≤ C := by simpa using h.moment

lemma Pays.bound [NormedSpace ℝ E] (h : Pays ν 1 f C) : ‖∫ x, f x ∂ν‖ ≤ C :=
  (norm_integral_le_integral_norm f).trans h.cost

lemma pays_of_int (hf : Integrable f ν) (hle : (∫ x, ‖f x‖ ∂ν) ≤ C) : Pays ν 1 f C :=
  pays_of_moment one_ne_zero ((integral_nonneg fun x => norm_nonneg _).trans hle)
    hf.1 (by simpa using hf.norm) (by simpa)

lemma pays_sum (hp : p ≠ 0) {ι : Type} {s : Finset ι} {f : ι → α → E} {c : ι → ℝ}
    (h : ∀ i ∈ s, Pays ν p (f i) (c i)) : Pays ν p (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pays_zero (ν := ν) (E := E) hp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h _ (by simp [hj]))

lemma Pays.prodMk (h : Pays ν p f C) {g : α → F} (k : Pays ν p g D) :
    Pays ν p (fun x => (f x, g x)) (C+D) := by
  refine (h.norm.add k.norm).mono (h.meas.prodMk k.meas) (.of_forall fun x => ?_)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)

lemma pays_pi (hp : p ≠ 0) {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, NormedAddCommGroup (G i)] {g : ∀ i, α → G i} {c : ι → ℝ}
    (h : ∀ i, Pays ν p (g i) (c i)) :
    Pays ν p (fun x i => g i x) (∑ i, c i) := by
  classical
  refine (pays_sum hp (f := fun i x => Pi.single i (g i x)) ?_).congr
    (.of_forall fun x => Finset.univ_sum_single (fun i => g i x))
  intro i _
  exact (h i).mono ((continuous_single i).comp_aestronglyMeasurable (h i).meas)
    (.of_forall fun _ => (Pi.norm_single _).le)

lemma Pays.mono_measure (h : Pays ν p f C) {ν' : Measure α} (hle : ν' ≤ ν) : Pays ν' p f C :=
  ⟨h.pos, h.nonneg, h.meas.mono_measure hle, (eLpNorm_mono_measure f hle).trans h.le⟩

lemma tile_shift (a b : ℝ) : MeasurePreserving (· + b) (tile a) (tile (a+b)) := by
  have e : (· + b) ⁻¹' Set.Ioc (a+b) (a+b+1) = Set.Ioc a (a+1) := by
    ext x
    simp [add_right_comm a b 1]
  unfold tile; rw [← e]
  exact (measurePreserving_add_right _ _).restrict_preimage measurableSet_Ioc

lemma integral_tile [NormedSpace ℝ E] (a : ℝ) (f : ℝ → E) :
    ∫ y in a..a+1, f y = ∫ y, f y ∂tile a :=
  intervalIntegral.integral_of_le (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
