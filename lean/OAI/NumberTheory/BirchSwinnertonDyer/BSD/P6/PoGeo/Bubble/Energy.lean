module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Slab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Color
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Energy cost of collar collapses

Plate smooth homotopies, uniform form-length estimate via chart blades
and uniform derivative control, energy via thin slabs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open Topology

namespace BSD.P6.PoGeo.Bubble

open Plate
open scoped unitInterval ContDiff

variable {X : Type} [TopologicalSpace X] {C : Scene X}

def slide (t : ℝ) : I := ⟨Real.smoothTransition t,
  Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

@[simp] lemma slide_zero : slide 0 = 0 := Subtype.ext Real.smoothTransition.zero
@[simp] lemma slide_one : slide 1 = 1 := Subtype.ext Real.smoothTransition.one

namespace Patch

variable {ι : Type} [Fintype ι]
variable {P : Patch X ι}

lemma smooth_slide (he : (Salon (ι → ℂ)).Map C P.chart) (r : ℝ) :
    ((Room ℝ).prod C.toStage).Smooth C (fun p => P.move r (slide p.1) p.2) := by
  have := C.t2
  let E := Room (ι → ℂ)
  have hs : ((Room ℝ).prod E).Smooth E (fun p => P.squash r (slide p.1) p.2) :=
    Stage.smooth_room_iff.mpr (P.contDiff_squash r slide Real.smoothTransition.contDiff)
  intro p
  have h₁ := (Room ℝ).smooth_fst C.toStage p
  have h₂ := (Room ℝ).smooth_snd C.toStage p
  by_cases h : p.2 ∈ P.chart.target
  · have h' := P.squash_mapsTo r (slide p.1) (P.chart.map_target h)
    refine (((h₁.prodMk (h₂.trans (he.hol_inv h).smooth)).trans hs.smoothAt).trans
      (he.hol h').smooth).congr ?_
    filter_upwards [h₂.continuousAt (P.chart.open_target.mem_nhds h)] with q hq
    exact (_root_.ite_eq_left hq).symm
  · have h' : p.2 ∉ P.shell := by
      rintro ⟨u, hu, e⟩
      exact h (e ▸ P.chart.map_source (P.sub hu))
    refine h₂.congr ?_
    filter_upwards [h₂.continuousAt (P.compact_shell.isClosed.isOpen_compl.mem_nhds h')] with q hq
    exact (P.move_outside hq ..).symm

lemma smooth_move (he : (Salon (ι → ℂ)).Map C P.chart) (r : ℝ) :
    C.Smooth C (P.move r 1) := by
  simpa using ((C.smooth_const (Room ℝ) (c := (1 : ℝ))).prodMk C.smooth_id).trans
    (smooth_slide he r)

lemma pull_chart (he : (Salon (ι → ℂ)).Map C P.chart) (r : ℝ)
    {u : ι → ℂ} (hu : u ∈ P.chart.source) (a : C.Form) :
    (Room _).pull C P.chart (C.pull C (P.move r 1) a) u =
      Blade.pullCL (fderiv ℝ (P.squash r 1) u)
        ((Room _).pull C P.chart a (P.squash r 1 u)) := by
  let E := Room (ι → ℂ)
  have hs : E.Smooth E (P.squash r 1) := Stage.smooth_room_iff.mpr
    ((P.contDiff_squash r (fun _ => 1) contDiff_const).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))
  have h : (fun u => P.move r 1 (P.chart u)) =ᶠ[𝓝 u] (fun u => P.chart (P.squash r 1 u)) :=
    mem_of_superset (P.chart.open_source.mem_nhds hu) fun _ hv => P.move_chart hv ..
  exact ((he.hol hu).smooth.pull_pull (smooth_move he r _) a).trans
    ((E.pull_congr C.toStage h a).trans
      ((hs u).pull_pull (he.hol (P.squash_mapsTo _ _ hu)).smooth a).symm)

lemma length_move (g : Kahler C) (he : (Salon (ι → ℂ)).Map C P.chart) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ), |r| ≤ 1 → ∀ (a : C.Form) (x : X),
      g.length (C.pull C (P.move r 1) a) x ≤ B * g.length a (P.move r 1 x) := by
  have := C.t2
  obtain ⟨A, hA, hA'⟩ := g.length_bound P.chart (isCompact_closedBall ..)
    (fun _ hu => he.hol (P.sub hu)) (fun _ hu => (he.localIso (P.sub hu)).toLocalIso.bijective)
  obtain ⟨B, hB⟩ := P.bounded_deriv
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : (ι → ℂ) →L[ℝ] ι → ℂ) B).exists_bound_of_continuousOn
    (Blade.contDiff_pullCL 0).continuous.continuousOn
  refine ⟨max (A * (D * A)) 1, zero_le_one.trans (le_max_right ..), fun r hr a x => ?_⟩
  by_cases hx : x ∈ P.shell
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (g.length_nonneg ..))
    rcases hx with ⟨u, hu, rfl⟩
    refine (hA' u hu _).1.trans ?_
    rw [mul_assoc, mul_assoc, pull_chart he _ (P.sub hu), P.move_chart (P.sub hu)]
    apply mul_le_mul_of_nonneg_left _ hA.le
    have hd := hD _ (mem_closedBall_zero_iff.mpr (hB r hr u))
    exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul hd
      (hA' _ (P.squash_mem_ball hu ..) _).2 (norm_nonneg _) ((norm_nonneg _).trans hd))
  · rw [P.move_outside hx]
    have h : P.move r 1 =ᶠ[𝓝 x] (fun x => x) := by
      filter_upwards [P.compact_shell.isClosed.isOpen_compl.mem_nhds hx] with y hy using P.move_outside hy ..
    refine le_trans ?_ (le_mul_of_one_le_left (g.length_nonneg ..) (le_max_right ..))
    unfold Kahler.length
    rw [C.pull_congr C.toStage h, C.pull_id]

end Patch

namespace Crawl

variable {ι : Type} {J : ι → Type} [∀ i, Fintype (J i)]
  {P : ∀ i, Patch X (J i)}

lemma smooth_slide (he : ∀ i, (Salon (J i → ℂ)).Map C (P i).chart)
    (is : List ι) (r : ℝ) :
    ((Room ℝ).prod C.toStage).Smooth C (fun p => path P is r (slide p.1) p.2) := by
  induction is with
  | nil =>
    simp only [path]
    exact (Room ℝ).smooth_snd _
  | cons i is ih =>
    simp only [path]
    exact (((Room ℝ).smooth_fst _).prodMk (Patch.smooth_slide (he i) _)).trans ih

lemma smooth_path (he : ∀ i, (Salon (J i → ℂ)).Map C (P i).chart)
    (is : List ι) (r : ℝ) : C.Smooth C (path P is r 1) := by
  simpa using ((C.smooth_const (Room ℝ) (c := (1 : ℝ))).prodMk C.smooth_id).trans
    (smooth_slide he is r)

variable [CompactSpace X]

lemma length_path (g : Kahler C) (he : ∀ i, (Salon (J i → ℂ)).Map C (P i).chart)
    (is : List ι) {a : C.Form} (ha : ∀ x, C.Good a x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, |r| ≤ 1 → ∀ x : X,
      g.length (C.pull C (path P is r 1) a) x ≤ B := by
  induction is with
  | nil =>
    have hc : Continuous (g.length a) :=
      continuous_iff_continuousAt.mpr fun x => g.continuousAt_length (ha x)
    obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
    refine ⟨max B 0, le_max_right .., fun r _ x => ?_⟩
    rw [show path P [] r 1 = (fun x => x) from funext fun _ => by rw [path], C.pull_id]
    exact (hB (mem_range_self _)).trans (le_max_left ..)
  | cons i is ih =>
    obtain ⟨B₁, h₁, hB₁⟩ := Patch.length_move g (he i)
    obtain ⟨B₂, h₂, hB₂⟩ := ih
    refine ⟨B₁ * B₂, mul_nonneg h₁ h₂, fun r hr x => ?_⟩
    rw [show path P (i :: is) r 1 = (fun x => path P is r 1 ((P i).move r 1 x)) from
      funext fun _ => by rw [path],
      ← (Patch.smooth_move (he i) r).pull_pull (smooth_path he is r)]
    exact (hB₁ r hr _ x).trans (mul_le_mul_of_nonneg_left (hB₂ r hr _) h₁)

end Crawl

open scoped ComplexOrder

variable [CompactSpace X]

lemma Thin.energy {g : Kahler C} {S : ℝ → Set X} (hs : Thin C g.vol S)
    (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r > (0 : ℝ), ∀ a : C.Form,
      C.Test a → (∀ x ∉ S r, a x = 0) → (∀ x, g.length a x ≤ B) →
      g.L2 a ≤ D * r := by
  obtain ⟨K, hK, h⟩ := hs
  refine ⟨Real.sqrt (B ^ 2 * K), Real.sqrt_nonneg _, fun r hr a ha haz hab => ?_⟩
  obtain ⟨w, hw, nw, mw, bw⟩ := h r hr
  have hv : C.Test g.vol := C.test_compact g.good_vol
  have hh : g.ip a a ≤ ((B ^ 2 : ℝ) : ℂ) * C.integral (w • g.vol) := by
    rw [← smul_eq_mul, ← map_smul]
    apply C.orientation.integral_mono (g.test_density ha) ((hv.weight hw).smul _)
    intro x
    rw [Pi.smul_apply, Stage.weight_apply, g.density_vol]
    change C.orientation.Nonneg x ((↑(B ^ 2 : ℝ) : ℂ) • (w x : ℂ) • g.vol x - _)
    rw [smul_smul, ← sub_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    refine (g.pos_vol x).nonneg.smul ⟨sub_nonneg.mpr ?_, rfl⟩
    by_cases hx : x ∈ S r
    · exact (pow_le_pow_left₀ (g.length_nonneg ..) (hab x) 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (mw x hx))
    · rw [(g.length_zero_iff ..).mpr (haz x hx), zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (nw x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, g.L2_sq ha]
  refine hh.1.trans ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans bw) (sq_nonneg _)

namespace Crawl

variable {ι : Type} {J : ι → Type} [∀ i, Fintype (J i)]
  {P : ∀ i, Patch X (J i)}

/-- All below-type projections of the collapsed form have uniformly small
energy. -/
lemma energy_path (g : Kahler C)
    (he : ∀ i, (Salon (J i → ℂ)).Map C (P i).chart)
    (is : List ι) {a : C.Form} (ha : ∀ x, C.Good a x) {p : ℤ} (hp : C.High p a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ q < p,
      g.L2 (C.left q (C.pull C (path P is r 1) a)) ≤ B * r := by
  have := C.t2
  let S (r : ℝ) := ⋃ (i : {i // i ∈ is}) (j : J i), (P i).slab r j
  have : Finite {i // i ∈ is} := is.finite_toSet
  have ht : Thin C g.vol S := Thin.finite fun i => Thin.finite
    (Patch.thin_slab (he i) (C.test_compact g.good_vol))
  obtain ⟨A, _, hA⟩ := length_path g he is ha
  obtain ⟨B, b, hB⟩ := ht.energy A
  refine ⟨B, b, fun r hr q hq => hB r hr.1 _ (C.test_compact fun x =>
    ((ha _).pull (smooth_path he is r x)).left q) ?_ ?_⟩
  · intro x hx
    have hs : IsClosed (S r) := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite
      fun j => ((P i).compact_slab r j).isClosed
    have e : path P is r 1 =ᶠ[𝓝 x] (fun x => x) := by
      filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
      exact path_off P is hr.1 (fun i hi j hj =>
        hy (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨j, hj⟩⟩)) _
    rw [C.left_apply, C.pull_congr C.toStage e, C.pull_id]
    exact hp.apply x q hq
  · intro x
    refine le_trans ?_ (hA r ((abs_of_pos hr.1).le.trans hr.2) x)
    exact Real.sqrt_le_sqrt ((g.herm x).h_left_le q _).1

end Crawl

omit [CompactSpace X] in
/-- Vanishing pulled back along maps into the closed subspace. -/
def Relative (C : Scene X) (D : Set X) (a : C.Form) : Prop :=
  ∀ (f : X → X) (x : X), C.Smooth C f → (∀ᶠ y in 𝓝 x, f y ∈ D) →
    C.pull C f a x = 0

variable {δ : Type}

structure Program (C : Scene X) (D : δ → Set X) (f : X → X) : Prop where
  smooth : C.Smooth C f
  homotopy : ∃ h : ℝ × X → X, ((Room ℝ).prod C.toStage).Smooth C h ∧
    (∀ x, h (0, x) = x) ∧ (∀ x, h (1, x) = f x) ∧
    ∀ (t : ℝ) (i : δ), MapsTo (fun x => h (t, x)) (D i) (D i)

/-- Atlas adapted to divisor and gauge. -/
def System (C : Scene X) (D : δ → Set X) (ρ : X → ℝ) : Prop :=
  ∀ x, ∃ (ι : Type) (_ : Fintype ι) (P : Patch X ι),
    (Salon (ι → ℂ)).Map C P.chart ∧ P.Adapted D ρ ∧ x ∈ P.core

theorem collapse {D : δ → Set X} {ρ : X → ℝ}
    (sys : System C D ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (g : Kahler C) {a : C.Form} (ha : ∀ x, C.Good a x)
    {p : ℤ} (hp : C.High p a) (hd : ∀ i, Relative C (D i) a) :
    ∃ (N : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ f, Program C D f ∧
        (∀ x ∈ C.supp (C.pull C f a), r ^ N ≤ ρ x) ∧
        (∀ q < p, g.L2 (C.left q (C.pull C f a)) ≤ B * r) := by
  have := C.t2
  choose J fin P he had hx using sys
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => (P x).core)
    (fun x _ => (P x).open_core.mem_nhds (hx x))
  have cov (x : X) : ∃ i ∈ t.toList, x ∈ (P i).core := by simpa using ht (mem_univ x)
  obtain ⟨N, hN⟩ := Crawl.path_kill had hρ cov
  obtain ⟨B, b, hB⟩ := Crawl.energy_path g he t.toList ha hp
  refine ⟨N, B, b, ?_⟩
  filter_upwards [hN, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r hr hr'
  have hs := Crawl.smooth_path he t.toList r
  refine ⟨_, ⟨hs, ⟨_, Crawl.smooth_slide he t.toList r, by simp, by simp,
    fun u i => Crawl.path_mapsTo had t.toList r (slide u) i⟩⟩, ?_, hB r hr'⟩
  intro x hx
  by_contra! h
  obtain ⟨i, hi⟩ := hr x h
  refine C.notMem_supp.mpr ?_ hx
  filter_upwards [eventually_eventually_nhds.mpr hi] with y hy using hd i _ y hs hy

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
