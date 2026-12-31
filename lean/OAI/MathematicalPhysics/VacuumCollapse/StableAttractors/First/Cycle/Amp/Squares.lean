module

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Bulk L², local tools for the high-harmonic argument

We use `Gauge.LTwo` with the ordinary gauge: an O-bound on value at a
generic L² probe, charging once for the probe's budget. (For strongly
measurable fields this bounds the L² norm, including finiteness.)

* `LSq`: local L² bound. We probe only at points converging to the
  basepoint (`here`); that suffices to give an estimate on a neighborhood
  (`LSq.uniform`, using saturation with an *extra* budget for the generic
  constant). Conversely local probes are probes of any neighborhood.
* Local probes behave well under coordinates and projection (`Reprobe`).
* `LSqJet`: symbol bounds at local probes; so local L² derivative bounds.
* `Flux.estimate`: if u and v·∂u are L², then so is the
  hypersurface trace of u times the normal component of v. We
  use two normal factors so no distinction is needed between
  glancing and transverse directions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped Accelerate FastAdditive

/-! ## Local probes -/

variable {A B E F : Type}

section

variable [MeasurableSpace A] {μ ν : Measure A} {s : Set A}

lemma less_probe (e : μ ≤ ν) : lProbe μ ≤ lProbe ν :=
  tendsto_id'.mp (LProbe.tendsto_map (f := id) ENNReal.one_ne_top
    (Ev.all ⟨measurable_id, by simpa⟩))

lemma restrict_probe (ms : MeasurableSet s) :
    lProbe μ ⊓ 𝓟 {z | Ev (z.x ∈ s)} ≤ lProbe (μ.restrict s) := by
  intro _ h
  obtain ⟨u, p, ⟨C, t⟩, e⟩ := eventually_lProbe.mp h
  have q : LProbe.Test μ (s.indicator u) (fun x => x ∈ s → p x) := by
    refine ⟨C, ?_⟩
    evt [t]
    refine ⟨fun _ => Set.indicator_nonneg (fun x _ => t.1 x) _,
      (integrable_indicator_iff ms).mpr t.2.1, ?_, (ae_restrict_iff' ms).mp t.2.2.2⟩
    simpa [integral_indicator ms] using t.2.2.1
  rw [mem_inf_principal]
  refine (LProbe.test q).mono fun z h m => e z ?_
  evt [h, m]
  simpa [m] using h

end

/-- Probes for volume restricted to points tending to x. -/
def here [MeasureSpace A] [TopologicalSpace A] (x : A) : Filter (LProbe A) :=
  lProbe volume ⊓ 𝓟 {z | Cv z.x x}

section

variable [MeasureSpace A] [TopologicalSpace A] {x : A} [NormedAddCommGroup E]
  {f : ℋ (A → E)} {r : ℋ ℝ}

lemma here_cv : ∀ᶠ z in here x, Cv z.x x :=
  mem_inf_of_right (mem_principal_self _)

lemma here_le [OpensMeasurableSpace A] {s} (h : s ∈ 𝓝 x) :
    here x ≤ lProbe (volume.restrict s) := by
  obtain ⟨U, b, o, i⟩ := mem_nhds_iff.mp h
  apply le_trans _ (less_probe (Measure.restrict_mono b le_rfl))
  apply le_trans _ (restrict_probe o.measurableSet)
  exact inf_le_inf le_rfl (principal_mono.mpr fun _ c => c.ev (o.mem_nhds i))

/-- L² cost near x. -/
def LSq (f : ℋ (A → E)) (x : A) (r : ℋ ℝ) : Prop :=
  ∀ᶠ z in here x, ordinary.Dom (f z.x) (r * z.b)

/-- Local probe estimates give L² estimates on some neighborhood. -/
lemma LSq.uniform [FirstCountableTopology A] (q : LSq f x r) :
    ∃ U ∈ 𝓝 x, ∀ᶠ z in lProbe volume,
      Ev (z.x ∈ U) → ordinary.Dom (f z.x) (r * z.b) := by
  obtain ⟨u, p, test, h⟩ := eventually_lProbe.mp (eventually_inf_principal.mp q)
  obtain ⟨S, s, e⟩ := Spillover.uniform (l := 𝓝 x ×ˢ atTop)
    (fun z : A × ℝ => ∀ b, (p z.1 ∧ √(u z.1) ≤ b) → ‖f z.1‖ ≤ z.2 * |r*b|)
    (fun z cz => Ev.forall_iff.mpr fun b => Ev.imp_iff.mpr fun hb => by
      obtain ⟨C, c⟩ := h ⟨z.1, b⟩ hb cz.fst
      evt [c, cz.snd.eventually (eventually_ge_atTop C)] with c l
      exact c.trans (mul_le_mul_of_nonneg_right l (abs_nonneg _)))
  obtain ⟨U, a, J, j, t⟩ := mem_prod_iff.mp s
  obtain ⟨C, c⟩ := nonempty_of_mem j
  refine ⟨_, a, (LProbe.test test).mono fun z hz m => ⟨C, ?_⟩⟩
  evt [e, hz, m]
  exact e (z.x, C) (t ⟨m, c⟩) _ hz

lemma LSq.cover [FirstCountableTopology A] {μ : Measure A} (le : μ ≤ volume)
    {K} (k : IsCompact K) (m : ∀ᵐ x ∂μ, x ∈ K) (q : ∀ x ∈ K, LSq f x r) :
    ordinary.LTwo μ f r := by
  let P (s : Set A) := ∀ᶠ z in lProbe volume,
    Ev (z.x ∈ s) → ordinary.Dom (f z.x) (r * z.b)
  suffices h : P K from
    (LProbe.ae (Ev.all m)).mp (Eventually.filter_mono (less_probe le) h)
  refine k.induction_on ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ e => by simp at e
  · exact fun _ _ sub h => h.mono fun _ a b => a (b.mono fun m => sub m)
  · intro _ _ a b
    filter_upwards [a, b] with z h i
    exact fun e => (Ev.or_iff.mp e).elim h i
  · intro x m
    obtain ⟨_, o, h⟩ := (q x m).uniform
    exact ⟨_, mem_nhdsWithin_of_mem_nhds o, h⟩

lemma LSq.congr {g : ℋ (A → E)} (q : LSq f x r)
    (e : ∀ y : ℋ A, Cv y x → Ev (f y = g y)) : LSq g x r := by
  filter_upwards [q, here_cv] with z d c
  exact d.congr (e _ c)

end

section pull

variable [MeasureSpace A] [MeasureSpace B]

section
variable [TopologicalSpace A] [TopologicalSpace B]

/-- Carries local probes to local probes (with budget unchanged). -/
abbrev Reprobe (p : A → B) (x : A) :=
  Tendsto (fun z => (⟨p z.x, z.b⟩ : LProbe B)) (here x) (here (p x))

lemma reprobe [OpensMeasurableSpace A] {p : A → B} {x : A} {s}
    (o : s ∈ 𝓝 x) (k : ContinuousAt p x) (m : AEMeasurable p (volume.restrict s))
    {c : ENNReal} (hc : c ≠ ⊤)
    (le : (volume.restrict s).map p ≤ c • volume) : Reprobe p x := by
  apply tendsto_inf.mpr
  exact ⟨(LProbe.tendsto_map₀ (f := p) hc (Ev.all ⟨m, le⟩)).mono_left (here_le o),
    tendsto_principal.mpr (here_cv.mono fun _ cx => cx.post k)⟩

lemma LSq.pull [NormedAddCommGroup E] {f : ℋ (B → E)} {r : ℋ ℝ} {p : A → B} {x}
    (q : LSq f (p x) r) (t : Reprobe p x) :
    LSq (fun y => f (p y)) x r :=
  t.eventually q

end

variable
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]

open Module

scoped instance : Measure.IsAddHaarMeasure (volume : Measure (A × B)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma reprobe_fst {z : A × B} : Reprobe Prod.fst z := by
  obtain ⟨V, k, j⟩ := exists_compact_mem_nhds z.2
  apply reprobe (prod_mem_nhds univ_mem j) continuousAt_fst measurable_fst.aemeasurable
    (k.measure_lt_top (μ := volume)).ne
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.map_fst_prod]
  simp

omit [Measure.IsAddHaarMeasure (volume : Measure A)] in
private lemma haar (μ ν : Measure A) [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] :
    ∃ c : ENNReal, c ≠ ⊤ ∧ μ = c • ν :=
  ⟨_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul_of_regular _ _⟩

private lemma image_bound (j : B → A) (dim : finrank ℝ A = finrank ℝ B)
    {S K} (lip : LipschitzOnWith K j S) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ T, T ⊆ S → volume (j '' T) ≤ c * volume T := by
  obtain ⟨a, ha, e⟩ := haar (volume : Measure A) μH[finrank ℝ A]
  obtain ⟨b, hb, d⟩ := haar μH[finrank ℝ B] (volume : Measure B)
  refine ⟨a * (K:ENNReal)^(finrank ℝ B) * b, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ha (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne) hb, ?_⟩
  intro T h
  have l := (lip.mono h).hausdorffMeasure_image_le (Nat.cast_nonneg (finrank ℝ B))
  rw [d, Measure.smul_apply, smul_eq_mul, ENNReal.rpow_natCast] at l
  rw [e, Measure.smul_apply, smul_eq_mul, dim, mul_assoc, mul_assoc]
  exact mul_le_mul_right l _

/-- Pullback via coordinate change. For the measure bound, use a local
Lipschitz estimate on the inverse (Hausdorff measure). -/
theorem reprobe_chart {x : A} (p : A → B) (j : B → A)
    (dim : finrank ℝ A = finrank ℝ B)
    (hp : CAt 1 p x) (hj : CAt 1 j (p x))
    (left : ∀ᶠ y in 𝓝 x, j (p y) = y) :
    Reprobe p x := by
  obtain ⟨K, T, t, k⟩ := ContDiffAt.exists_lipschitzOnWith hj
  obtain ⟨c, hc, h⟩ := image_bound j dim k
  have n := hp.continuousAt.tendsto.eventually t
  obtain ⟨W, s, w, l⟩ := mem_nhds_iff.mp ((left.and n).and (hp.ev (by decide)))
  have m : AEMeasurable p (volume.restrict W) :=
    ContinuousOn.aemeasurable (fun _ h => (s h).2.continuousAt.continuousWithinAt)
      w.measurableSet
  apply reprobe (w.mem_nhds l) hp.continuousAt m hc
  rw [Measure.le_iff]
  intro S ms
  rw [Measure.map_apply_of_aemeasurable m ms, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' w.measurableSet]
  calc
    _ ≤ volume (j '' (S ∩ T)) :=
      measure_mono (fun y hy =>
        ⟨_, ⟨hy.1, (s hy.2).1.2⟩, (s hy.2).1.1⟩)
    _ ≤ _ := (h _ Set.inter_subset_right).trans
      (mul_le_mul_right (measure_mono Set.inter_subset_left) _)

end pull

/-! ## Local jets -/

section jets

variable {ι κ : Type} [MeasureSpace A] [MeasureSpace B]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [Axes A ι]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [Axes B κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The order-n symbol bound at generic local probes with L² budget;
derivatives cost 1. Does not by itself assert regularity everywhere. -/
def LSqJet (n : ℕ) (f : ℋ (A → E)) (x : A) (r : ℋ ℝ) : Prop :=
  ∀ᶠ z in here x, ordinary.Sym n f z.x (fun _ => 1) (r * z.b)

namespace LSqJet

variable {f : ℋ (A → E)} {x : A} {r s : ℋ ℝ} {n : ℕ}

lemma relax (q : LSqJet n f x r) (l : ordinary.Dom r s) : LSqJet n f x s :=
  Eventually.mono q fun _ h => h.mono (l.mul_right _)

lemma lower (q : LSqJet n f x r) {m} (l : m ≤ n) : LSqJet m f x r :=
  Eventually.mono q fun _ h => h.lower (by exact_mod_cast l)

lemma base (q : LSqJet n f x r) : LSq f x r := Eventually.mono q fun _ h => h.val

lemma zero : LSqJet n (0 : ℋ (A → E)) x r := Eventually.of_forall fun _ => .zero

lemma pd (q : LSqJet (n+1) f x r) (i : ι) : LSqJet n (StableAttractors.pd i f) x r :=
  Eventually.mono q fun _ h => by simpa using h.pd (l := n) i (by simp)

lemma start (c : ∀ y : ℋ A, Cv y x → Ev (CAt 0 f y))
    (l : LSq f x r) : LSqJet 0 f x r := by
  filter_upwards [l, here_cv] with z d cv
  exact (Gauge.Drift.build0 (.of_ev (c _ cv))).sym d

lemma step [Finite ι] (c : ∀ y : ℋ A, Cv y x → Ev (CAt ↑(n+1 : ℕ) f y))
    (l : LSq f x r) (p : ∀ i, LSqJet n (StableAttractors.pd i f) x r) : LSqJet (n+1) f x r := by
  filter_upwards [l, eventually_all.mpr p, here_cv] with z d h cv
  push_cast at c ⊢
  exact (Gauge.Drift.of_pd_succ (.of_ev (c _ cv)) (fun i => by simpa using h i)).sym d

lemma congr {g : ℋ (A → E)} (q : LSqJet n f x r)
    (e : ∀ y : ℋ A, Cv y x → Ev (f y = g y)) : LSqJet n g x r := by
  filter_upwards [q, here_cv] with z h cv
  exact h.congr (Spillover.germ (p := fun y => g y = f y)
    (fun _ c => (e _ c).mono Eq.symm) cv)

lemma add {g : ℋ (A → E)} (q : LSqJet n f x r) (w : LSqJet n g x r) :
    LSqJet n (f+g) x r := by
  filter_upwards [q, w] with _ a b
  exact a.add b

lemma sum {f : ℋ (κ → A → E)} {s : Finset κ}
    (q : ∀ i ∈ s, LSqJet n (f i) x r) :
    LSqJet n (fun y => ∑ i ∈ s, f i y) x r := by
  simpa only [Finset.sum_apply] using
    Finset.sum_induction (fun i [Cur] => f i)
      (fun g : ℋ _ => LSqJet n (fun z => g z) x r) (fun _ _ => add) zero q

lemma post {L : A → E →L[ℝ] F} (q : LSqJet n f x r) (l : CAt n L x) :
    LSqJet n (fun y => L y (f y)) x r := by
  filter_upwards [q, here_cv] with _ h c
  simpa using (CvJet.fixed l c).sym.eval h

lemma smul {L : A → ℝ} (q : LSqJet n f x r) (l : CAt n L x) :
    LSqJet n (fun y => L y • f y) x r :=
  q.post (l.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ E)))

lemma pull [Finite κ] {p : A → B} {g : ℋ (B → E)}
    (q : LSqJet n g (p x) r) (l : CAt n p x) (t : Reprobe p x) :
    LSqJet n (fun y => g (p y)) x r := by
  let := Fintype.ofFinite κ
  filter_upwards [t.eventually q, here_cv] with _ h c
  exact h.comp (CvJet.fixed l c).sym.drift.fits_one

end LSqJet
end jets

/-! ## Local flux estimate -/

namespace Flux

variable {G ι : Type} [MeasureSpace G] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

variable [Axes G ι] {f : ℝ × G → ℝ}

abbrev half (G : Type) [MeasureSpace G] :=
  Measure.prod (volume.restrict (Set.Iic (0:ℝ))) (volume : Measure G)

omit [BorelSpace G] in
lemma half_le : half G ≤ volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

lemma part (c : ∀ x, CAt 1 f x) (s : HasCompactSupport f) (i : Unit ⊕ ι) :
    Integrable (pd i f) (half G) :=
  (integrable_pd_of_compact s c i).mono_measure half_le

lemma flat (c : ∀ x, CAt 1 f x) (s : HasCompactSupport f) (i : ι) :
    ∫ x, pd (.inr i) f x ∂half G = 0 := by
  rw [integral_prod _ (part c s _)]
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero ..)
  have p : Isometry (fun y : G => (t, y)) := by intro _ _; simp [Prod.edist_eq]
  refine Eq.trans ?_ (integral_pd_zero_of_compact (μ := volume)
    (a := fun y => f (t, y)) (s.comp_isClosedEmbedding p.isClosedEmbedding)
    (fun y => (c (t, y)).right) i)
  exact integral_congr_ae (Eventually.of_forall fun y =>
    (fderiv_right (c (t, y)).diff1 (axis G i)).symm)

lemma face (c : ∀ x, CAt 1 f x) (s : HasCompactSupport f) :
    (∫ x, pd (Sum.inl ()) f x ∂half G) = ∫ y, f (0, y) := by
  rw [integral_prod_symm _ (part c s _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have p : Isometry (fun t : ℝ => (t, y)) := by intro _ _; simp [Prod.edist_eq]
  have cg : ContDiff ℝ 1 (fun t => f (t, y)) :=
    contDiff_iff_contDiffAt.mpr fun _ => (c _).left
  refine Eq.trans ?_ (HasCompactSupport.integral_Iic_deriv_eq cg
    (s.comp_isClosedEmbedding p.isClosedEmbedding) 0)
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (fderiv_left (c (t, y)).diff1 1).symm)

lemma divergence [Fintype ι] (g : Unit ⊕ ι → ℝ × G → ℝ)
    (c : ∀ i x, CAt 1 (g i) x) (s : ∀ i, HasCompactSupport (g i)) :
    (∫ x, ∑ i, pd i (g i) x ∂half G) = ∫ y, g (.inl ()) (0, y) := by
  rw [integral_finsetSum _ (fun i _ => part (c i) (s i) i), Fintype.sum_sum_type]
  simp [face (c _) (s _), flat (c _) (s _)]

variable [Fintype ι]

/-- Control flux through a flat face by the divergence. -/
lemma boundary {g : ℋ (Unit ⊕ ι → ℝ × G → ℝ)} {r : ℋ ℝ}
    {K : Set (ℝ × G)} (k : IsCompact K)
    (ok : Ev (∀ i, Function.support (g i) ⊆ K ∧ ∀ x ∈ K, CAt 1 (g i) x))
    (pos : Ev (∀ y, 0 ≤ g (.inl ()) (0, y)))
    (d : ∀ᶠ z in lProbe volume, Ev (z.x ∈ K) →
      ordinary.Dom (∑ i, pd i (g i) z.x) (r * z.b^2)) :
    ordinary.OneProbe volume (fun y => g (.inl ()) (0, y)) r := by
  have reg : Ev ((∀ i x, CAt 1 (g i) x) ∧ (∀ i, HasCompactSupport (g i))) := by
    evt [ok]
    refine ⟨fun i x => ?_, fun i => .of_support_subset_isCompact k (ok i).1⟩
    by_cases h : x ∈ K
    · exact (ok i).2 x h
    apply CAt.congr (f := 0) contDiffAt_const
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds h] with z hz
    exact not_not.mp (fun he => hz ((ok i).1 he))
  apply Gauge.OneProbe.of_nonneg pos
  · evt [reg]
    have ig : Isometry (fun y : G => ((0:ℝ), y)) := by intro _ _; simp [Prod.edist_eq]
    have c : Continuous (g (.inl ())) :=
      continuous_iff_continuousAt.mpr fun _ => (reg.1 _ _).continuousAt
    exact (c.comp ig.continuous).integrable_of_hasCompactSupport
      ((reg.2 _).comp_isClosedEmbedding ig.isClosedEmbedding)
  have f : ordinary.OneProbe (half G) (fun x => ∑ i, pd i (g i) x) r := by
    filter_upwards [d.filter_mono (less_probe half_le)] with z d
    by_cases m : Ev (z.x ∈ K)
    · exact d m
    apply Gauge.Dom.zero.congr
    evt [ok, Ev.not_iff.mpr m] with ok hx
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra ne
    exact hx (closure_minimal (ok i).1 k.isClosed
      (tsupport_fderiv_apply_subset ℝ (axis _ i) (subset_tsupport _ ne)))
  exact f.integral.congr (reg.mono fun a => divergence g a.1 a.2)

include ι

/-- Use current `g = m f²` where `m = χ v_normal v`. The divergence then
contains `f` times a bounded combination of `f` and its `v`-derivative; the flux
sees `(v_normal f)²` times the cutoff `χ`. -/
lemma multiplier {K} (s : IsCompact K) {χ : ℝ × G → ℝ}
    (c : ∀ x, CAt 1 χ x) (pos : ∀ x, 0 ≤ χ x) (k : Function.support χ ⊆ K)
    {v : ℝ × G → ℝ × G} (vc : ∀ x ∈ K, CAt 1 v x)
    {f : ℋ (ℝ × G → ℝ)} (h : Ev (∀ x ∈ K, CAt 1 f x))
    {r : ℋ ℝ} (q : ∀ᶠ z in lProbe volume, Ev (z.x ∈ K) →
      ordinary.Dom (f z.x) (r * z.b) ∧
      ordinary.Dom (fderiv ℝ f z.x (v z.x)) (r * z.b)) :
    ordinary.OneProbe volume (fun y => χ (0, y) * ((v (0, y)).1 * f (0, y))^2) (r^2) := by
  let a x := χ x * (v x).1
  let m i x := a x * Axes.coord i (v x)
  let d x := ∑ i, pd i (m i) x
  have ac x hx : CAt 1 a x := (c x).mul (vc x hx).fst
  have mc x hx i : CAt 1 (m i) x := (ac x hx).mul ((vc x hx).clm _)
  let g : ℋ (Unit ⊕ ι → ℝ × G → ℝ) := fun i x => m i x * (f x * f x)
  have face [Cur] y : g (.inl ()) (0, y) = χ (0, y) * ((v (0, y)).1 * f (0, y))^2 := by
    change χ _ * (v (0, y)).1 * (v (0, y)).1 * _ = _
    ring
  simp_rw [← face]
  refine boundary s ?_ ?_ ?_
  · evt [h]
    intro i
    refine ⟨?_, fun x hx => (mc x hx i).mul ((h x hx).mul (h x hx))⟩
    intro x hx
    exact k (fun he => hx (by simp [g, m, a, he]))
  · exact Ev.all fun y => by rw [face]; exact mul_nonneg (pos _) (sq_nonneg _)
  filter_upwards [q] with z q
  intro hx
  obtain ⟨x, xm, cx⟩ := exists_cv_mem s hx
  have dc : ContinuousAt d x :=
    tendsto_finsetSum _ fun i _ => ((mc x xm i).pd i (l := 0) le_rfl).continuousAt
  have b := (cx.post dc).dom.mul (q hx).1
  have e := ((cx.post (ac x xm).continuousAt).dom.const_mul 2).mul (q hx).2
  have t := (q hx).1.mul (b.add e)
  simp only [one_mul, ← sq, mul_pow] at t
  apply t.congr
  evt [h, hx]
  set x := z.x with x_def
  have calc_pd i : pd i (g i) x = f x * (pd i (m i) x * f x +
      2 * a x * (Axes.coord i (v x) * pd i f x)) := by
    have u := (h x hx).diff1
    unfold g
    rw [pd_mul i (mc x hx i).diff1
      (show DifferentiableAt ℝ (fun y => f y * f y) x from u.mul u), pd_mul i u u]
    unfold m
    ring
  simp only [calc_pd, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    d, fderiv_eq_sum, smul_eq_mul]

/-- Local L² bounds for `f` and `v·∂f` yield a local L² trace bound
for `v_normal * f` at the same cost. -/
theorem estimate {z : G} {f : ℋ (ℝ × G → ℝ)} {v : ℝ × G → ℝ × G}
    {r : ℋ ℝ} (cv : CAt 1 v (0, z))
    (cf : ∀ x : ℋ (ℝ × G), Cv x (0, z) → Ev (CAt 1 f x))
    (q : LSq f (0, z) r)
    (w : LSq (fun x => fderiv ℝ f x (v x)) (0, z) r) :
    LSq (fun y => (v (0, y)).1 * f (0, y)) z r := by
  obtain ⟨U, o, h⟩ := Spillover.uniform (fun x => CAt 1 f x) cf
  obtain ⟨V, t, q⟩ := q.uniform
  obtain ⟨W, u, w⟩ := w.uniform
  obtain ⟨R, Rp, k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem t u) (inter_mem o (cv.ev (by decide))))
  let χ : ContDiffBump ((0:ℝ), z) := ⟨R/2, R, half_pos Rp, half_lt_self Rp⟩
  have d := multiplier (r := r) (isCompact_closedBall ((0:ℝ), z) R) (fun _ => χ.contDiff.contDiffAt)
    χ.nonneg' (by rw [χ.support_eq]; exact Metric.ball_subset_closedBall)
    (fun _ hx => (k hx).2.2) (h.mono fun g _ hx => g _ (k hx).2.1)
    (by
      filter_upwards [q, w] with _ a b
      exact fun m => ⟨a (m.mono fun p => (k p).1.1), b (m.mono fun p => (k p).1.2)⟩)
  filter_upwards [Eventually.filter_mono inf_le_left d, here_cv] with y h cy
  apply Gauge.probe_dom_of_sq
  simp only [mul_pow]
  apply h.congr
  evt [(tendsto_const_nhds.prodMk_nhds cy).eventually χ.eventuallyEq_one] with one
  simp [one, mul_pow]

variable {y : G} {r : ℋ ℝ}

/-- Basic whole-derivative trace theorem on a flat face. -/
lemma flat_trace [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℋ (ℝ × G → F)}
    (c : ∀ z : ℋ (ℝ × G), Cv z (0, y) → Ev (CAt 1 f z))
    (h : LSqJet 1 f (0, y) r) :
    LSq (fun y => f (0, y)) y r := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  let v (_ : ℝ × G) := axis (ℝ × G) (Sum.inl ())
  have q i : LSq (fun y => Axes.coord i (f (0, y))) y r := by
    have k := h.post (contDiffAt_const (c := Axes.coord i))
    have w := estimate (v := v) contDiffAt_const
      (fun z cz => (c z cz).mono fun g => g.clm _) k.base (k.pd (.inl ())).base
    simpa [v] using w
  filter_upwards [eventually_all.mpr q] with z d
  exact .of_coord d

variable [MeasureSpace A] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]

/-- Flux trace in a chart. -/
lemma chart (p : ℝ × G → A) (j : A → ℝ × G)
    (dim : Module.finrank ℝ (ℝ × G) = Module.finrank ℝ A)
    (P : CAt 1 p (0, y)) (J : CAt 2 j (p (0, y)))
    (l : j ∘ p = id) (k : p ∘ j = id)
    {f : ℋ (A → ℝ)} {v : A → A}
    (cv : CAt 1 v (p (0, y)))
    (cf : ∀ x : ℋ A, Cv x (p (0, y)) → Ev (CAt 1 f x))
    (q : LSq f (p (0, y)) r)
    (w : LSq (fun x => fderiv ℝ f x (v x)) (p (0, y)) r) :
    LSq (fun y =>
      (fderiv ℝ j (p (0, y)) (v (p (0, y)))).1 * f (p (0, y))) y r := by
  let dir z := fderiv ℝ j (p z) (v (p z))
  have c : CAt 1 dir (0, y) := by
    have i : CAt 1 (fun x => fderiv ℝ j x (v x)) (p (0, y)) :=
      (J.fderiv_right (by decide)).clm_apply cv
    exact i.comp _ P
  have e : ∀ᶠ x in 𝓝 (0, y), j (p x) = x := Eventually.of_forall (congrFun l)
  have t := reprobe_chart p j dim P (J.lower (by decide)) e
  have reg (z : ℋ (ℝ × G)) (cz : Cv z (0, y)) : Ev (CAt 1 (f ∘ p) z) := by
    evt [cf (p z) (cz.post P.continuousAt), cz.ev (P.ev (by decide))] with F P
    exact F.comp _ P
  apply estimate c reg (q.pull t) ((w.pull t).congr _)
  intro z cz
  evt [reg z cz, (cz.post P.continuousAt).ev (J.ev (by decide))] with F J
  have d : j (p z) = z := congrFun l z
  have b := DFunLike.congr_fun (fderiv_comp (p z) (g := f ∘ p)
    (by rw [d]; exact F.diff1) (J.diff (by decide))) (v (p z))
  rw [Function.comp_assoc, k, d] at b
  exact b

end Flux

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp
