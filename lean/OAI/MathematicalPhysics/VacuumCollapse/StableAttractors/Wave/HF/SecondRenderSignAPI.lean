module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSign

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportEgorov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportSignShift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve

-- end internal

/-!
# Regularity for periodic sign equations (V G1)

First, no defect on a nonresonant interval. Test the defect at
the seam against an observable summing

* energy of transported data after integer multiples of the period,
  times summable weights (chosen to detect linear growth),
* energy on exterior patches reached after any time interval,
  times arbitrarily large weights.

Compactness in phase and polarization forces the defect to vanish
unless there is a trapped orbit and transported polarization growing
at most linearly in both directions.

Next, regularize/single out tails to apply this.

Public theorems `Flow.NoPoly.small`, `Flow.upgrade`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open Set Torus PDO Ray Filter

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

-- begin internal

namespace Trap

open scoped Matrix Matrix.Norms.Elementwise
open Metric
variable {α : Type} {u : ℋ (V d ι)}
abbrev Symbol (d : ℕ) (ι : Type) := Symb d (EndMat ι)

abbrev base (d : ℕ) : Set (Phase d) :=
  closedBall 0 Real.pi ×ˢ sphere 0 1

omit [DecidableEq ι] in
lemma on_base {a b : Symbol d ι} (ha : Obs a) (hb : Obs b)
    (h : ∀ z ∈ base d, ∀ x ∈ sphere 0 1, rform (a z) x ≤ rform (b z) x)
    (z : Phase d) (hz : z.2 ≠ 0) (x) : rform (a z) x ≤ rform (b z) x := by
  by_cases hx : x = 0
  · simp [hx, rform]
  have hn : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have hc : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨k, hk⟩ := (existsUnique_cube z.1).exists
  let w := (z.1 + step k, z.2)
  have hm : dil ‖z.2‖⁻¹ w ∈ base d :=
    ⟨cube_subset_ball d hk, mem_sphere_zero_iff_norm.mpr (by simp [dil, w, norm_smul, hn.ne'])⟩
  have hs : ‖x‖⁻¹ • x ∈ sphere 0 1 := by simp [norm_smul, hc.ne']
  have hy := h _ hm _ hs
  rw [rform_vec_smul, rform_vec_smul, ha.dil _ (by positivity) w hz,
    hb.dil _ (by positivity) w hz, Real.rpow_zero, one_smul, one_smul,
    show a w = a z from ha.per _ hz z.1 k, show b w = b z from hb.per _ hz z.1 k] at hy
  exact le_of_mul_le_mul_left hy (by positivity)

structure Pos (a : Symbol d ι) : Prop where
  obs : Obs a
  pos : ∀ z : Phase d, z.2 ≠ 0 → ∀ x, 0 ≤ rform (a z) x

omit [DecidableEq ι] in
lemma Pos.scale {a : Symbol d ι} (ha : Pos a) {c : ℝ} (hc : 0 ≤ c) : Pos (c • a) :=
  ⟨Cos.smul0 (Cos.const c) ha.obs, fun z hz x => by
    rw [Pi.smul_apply, rform_smul]
    exact mul_nonneg hc (ha.pos z hz x)⟩

lemma one : Pos (1 : Symbol d ι) := ⟨Cos.const 1, fun _ _ x => rform_one_nonneg x⟩

omit [DecidableEq ι] in
/-- If positive tests have defect sum (any finite subset) strictly
below the defect of a benchmark, they must all simultaneously be
at most the benchmark at some phase and polarization. -/
lemma sample (hu : Weak (H d ι) 0 u) {a : Symbol d ι} (ha : Obs a)
    (f : α → Symbol d ι) (hf : ∀ i, Pos (f i))
    (h : ∀ s : Finset α, (∑ i ∈ s, defect u (f i)) < defect u a) :
    ∃ z : Phase d, z.2 ≠ 0 ∧ ∃ x ≠ 0, ∀ i, rform (f i z) x ≤ rform (a z) x := by
  by_contra! bad
  let S : Set (Phase d × (ι → ℂ)) := base d ×ˢ sphere 0 1
  have hs : IsCompact S :=
    ((isCompact_closedBall ..).prod (isCompact_sphere ..)).prod (isCompact_sphere ..)
  let U i := {p : Phase d × (ι → ℂ) | rform (a p.1) p.2 < rform (f i p.1) p.2}
  have ne {z} (hz : z ∈ base d) : z.2 ≠ 0 := dist_ne_zero.mp
    ((mem_sphere.mp hz.2).trans_ne one_ne_zero)
  have cover : S ⊆ ⋃ i, interior (U i) := by
    intro p hp
    have hz := ne hp.1
    obtain ⟨i, hi⟩ := bad p.1 hz p.2
      (dist_ne_zero.mp ((mem_sphere.mp hp.2).trans_ne one_ne_zero))
    have cont (b) (hb : Obs b) :
        ContinuousAt (fun q => rform (b q.1) q.2) p :=
      (continuous_rform.continuousAt.comp
        (((hb.cat p.1 hz).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd) :)
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr
      ((cont a ha).eventually_lt (cont _ (hf i).obs) hi)⟩
  obtain ⟨s, hcov⟩ := hs.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  refine (h s).not_ge ?_
  rw [← defect_sum hu (fun i _ => (hf i).obs)]
  have ho : Obs (∑ i ∈ s, f i) :=
    Finset.sum_induction _ _ (fun _ _ => Cos.add) Cos.zero (fun i _ => (hf i).obs)
  refine defect_le hu ha ho (on_base ha ho (fun z hz x hx => ?_))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (show (z, x) ∈ S from ⟨hz, hx⟩))
  obtain ⟨his, hlt⟩ := mem_iUnion.mp hi
  let Q : Symbol d ι →+ ℝ := ⟨⟨fun a => rform (a z) x, rform_zero x⟩, fun _ _ => rform_add ..⟩
  have hlt : Q a < Q (f i) := (interior_subset hlt : (z, x) ∈ U i)
  change Q a ≤ Q (∑ i ∈ s, f i)
  rw [map_sum]
  exact hlt.le.trans (Finset.single_le_sum (fun i _ => (hf i).pos _ (ne hz) x) his)

/-- If the defect doesn't vanish, sample a phase and nonzero
polarization. There all positive zero-defect observables have to
vanish (as quadratic forms); and the prescribed family is bounded. -/
lemma sample_zero (hu : Weak (H d ι) 0 u) (hpos : 0 < defect u 1)
    (f : α → Symbol d ι) (hf : ∀ i, Pos (f i)) (hs : Summable (defect u ∘ f)) :
    ∃ z : Phase d, z.2 ≠ 0 ∧ ∃ x ≠ 0,
      (∃ C, ∀ i, rform (f i z) x ≤ C) ∧
      (∀ a, Pos a → defect u a = 0 → rform (a z) x = 0) := by
  let β := {a // Pos a ∧ defect u a = 0}
  let g : α ⊕ β → Symbol d ι := Sum.elim f Subtype.val
  have hg : ∀ i, Pos (g i)
    | .inl i => hf i
    | .inr a => a.2.1
  have hs' : Summable (defect u ∘ g) :=
    .sum _ hs (summable_zero.congr fun a => a.2.2.symm)
  obtain ⟨B, hB⟩ : ∃ B, (∑' i, defect u (g i)) < B * defect u 1 := by
    obtain ⟨B, hB⟩ := exists_gt ((∑' i, defect u (g i)) / defect u 1)
    exact ⟨B, (div_lt_iff₀ hpos).mp hB⟩
  have ho : Obs (B • (1 : Symbol d ι)) := Cos.smul0 (Cos.const B) one.obs
  obtain ⟨z, hz, x, hx, bd⟩ := sample hu ho g hg (fun s => by
    rw [defect_smul hu one.obs]
    exact (hs'.sum_le_tsum s (fun i _ =>
      defect_nonneg hu (hg i).obs (hg i).pos)).trans_lt hB)
  let C := rform (B • (1 : EndMat ι)) x
  refine ⟨z, hz, x, hx, ⟨C, fun i => bd (.inl i)⟩, fun a ha h0 => ?_⟩
  refine le_antisymm ?_ (ha.pos z hz x)
  by_contra! hlt
  obtain ⟨D, hD⟩ := exists_gt (max (C / rform (a z) x) 0)
  rw [max_lt_iff, div_lt_iff₀ hlt] at hD
  have h0' : defect u (D • a) = 0 := by rw [defect_smul hu ha.obs, h0, mul_zero]
  have hb : rform ((D • a) z) x ≤ C := bd (.inr ⟨_, ha.scale hD.2.le, h0'⟩)
  rw [Pi.smul_apply, rform_smul] at hb
  exact hD.1.not_ge hb

def cost (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|)^2

lemma cost_sum : Summable cost := by
  have hs : Summable (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa [cost, add_comm] using hs

lemma pull_form (F : Flow d ι) (j s t) (a : Symbol d ι) (z x) :
    rform (F.pull j s t a z) x = rform (a (F.ray s t z)) (F.wt j s t z *ᵥ x) := by
  rw [Flow.pull, Matrix.star_eq_conjTranspose, rform_pull]

def patch (χ : X d → ℂ) : Symbol d ι := fun z => ‖χ z.1‖^2 • 1

lemma patch_pos {χ : X d → ℂ} (hχ : Test χ) : Pos (patch (ι := ι) χ) := by
  have h : Obs (fun z : Phase d => ‖χ z.1‖^2) := by
    refine ⟨⟨fun _ _ x k => ?_, fun _ _ _ _ => ?_⟩, fun z _ => ?_⟩
    · simp only; rw [hχ.1]
    · rw [Real.rpow_zero, one_smul]; rfl
    · exact ((CAt.lower hχ.2.contDiffAt le_top).comp z contDiffAt_fst).norm_sq ℝ
  refine ⟨h.smul0 one.obs, fun _ _ x => ?_⟩
  rw [patch, rform_smul]
  exact mul_nonneg (sq_nonneg _) (rform_one_nonneg x)

/-- Invariance of the seam defect and exterior vanishing.
Argument u has already incurred the Sobolev shift j. -/
structure Seam (F : Flow d ι) (A : Set (X d)) (L j : ℝ) (u : ℋ (V d ι)) : Prop where
  reg : F.Reg 24 univ
  hp : Function.Periodic F.p L
  hb : Function.Periodic F.b L
  pos : 0 < L
  weak : Weak (H d ι) 0 u
  invariant : ∀ a, Obs a → defect u (F.pull j 0 L a) = defect u a
  ext : ∀ χ, Test χ → Disjoint (tsupport χ) (closure (cell A)) →
    ∀ t ∈ Icc 0 L, defect u (F.pull j 0 t (patch χ)) = 0

namespace Seam
variable {F : Flow d ι} {A} {L j} (h : Seam F A L j u)
include h

lemma pull {a} (ha : Pos a) (t : ℝ) : Pos (F.pull j 0 t a) :=
  ⟨h.reg.pull_cos (by decide) (subset_univ _) ha.obs j, fun z hz x => by
    rw [pull_form]
    exact ha.pos _ (h.reg.ray_ne (by decide) (subset_univ _) hz) _⟩

lemma periodic {a} (ha : Obs a) :
    Function.Periodic (fun t => defect u (F.pull j 0 t a)) L := by
  intro t
  have b := h.reg.pull_cos (s := L) (t := t+L) (by decide) (subset_univ _) ha j
  calc
    defect u (F.pull j 0 (t+L) a) = defect u (F.pull j 0 L (F.pull j L (t+L) a)) :=
      defect_congr_off_zero fun _ hz =>
        (h.reg.pull_trans (by decide) (subset_univ _) hz (subset_univ _) j a).symm
    _ = defect u (F.pull j L (t+L) a) := h.invariant _ b
    _ = defect u (F.pull j 0 t a) := defect_congr_off_zero fun z hz => by
      have he := h.reg.time_shift (s := 0) (t := t) (by decide) (subset_univ _) hz
        h.reg L (subset_univ _)
        (fun r _ y _ => congrFun (h.hp r) y) (fun r _ y _ => congrFun (h.hb r) y)
      rw [zero_add] at he
      rw [Flow.pull, Flow.pull, he.1, he.2]

/-- If a ray escaped, the energy on an exterior patch reached at
some time would give a contradictory zero-defect observable. -/
lemma trapped {z : Phase d} (hz : z.2 ≠ 0) {x} (hx : x ≠ 0)
    (hn : ∀ a, Pos a → defect u a = 0 → rform (a z) x = 0) :
    F.Trapped A z := by
  refine ⟨hz, fun t => ?_⟩
  by_contra hy
  let S := (closure (cell A))ᶜ
  have eq : cell S = S :=
    Per.cell_eq (fun p k => congrArg Not ((per_cell A).closure p k)) isClosed_closure.isOpen_compl
  obtain ⟨χ, hχ, hs, h1⟩ := exists_test_one (show (F.ray 0 t z).1 ∈ cell S from eq.symm ▸ hy)
  rw [eq] at hs
  obtain ⟨n, ht, _⟩ := existsUnique_add_zsmul_mem_Ico h.pos t 0
  rw [zero_add] at ht
  have hp := patch_pos (ι := ι) hχ
  have hde := ((h.periodic hp.obs).zsmul n t).symm.trans
    (h.ext χ hχ (disjoint_left.mpr fun _ hy => hs hy) _ (Ico_subset_Icc_self ht))
  have hz0 := hn _ (h.pull hp t) hde
  rw [pull_form, patch, h1.self_of_nhds, norm_one, one_pow, one_smul] at hz0
  have hx' : F.wt j 0 t z *ᵥ x ≠ 0 := by
    intro he
    apply hx
    rw [← Matrix.one_mulVec x,
      ← h.reg.wt_symm (s := 0) (t := t) (by decide) (subset_univ _) hz j,
      ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
  exact (rform_one_pos _ hx').ne' hz0

lemma periods (n : ℤ) : defect u (F.pull j 0 (n * L) 1) = defect u 1 := by
  have eq := (h.periodic one.obs).zsmul n 0
  beta_reduce at eq
  rw [zero_add, zsmul_eq_mul] at eq
  exact eq.trans (defect_congr_off_zero fun _ hz => F.pull_self _ _ _ hz)

/-- The weighted energies reached at periods have summable defect.
Thus `sample_zero` would give a trapped ray and a linearly bounded
polarization transported along it. -/
lemma vanishes (hn : F.NoPoly A L j) : Small (H d ι) 0 u := by
  rw [← defect_one_zero_iff h.weak]
  refine le_antisymm ?_ (defect_nonneg h.weak one.obs one.pos)
  by_contra! hpos
  let f (n : ℤ) := cost n • F.pull j 0 (n * L) 1
  obtain ⟨z, hz, x, hx, ⟨C, bd⟩, hnul⟩ :=
    sample_zero h.weak hpos f (fun n => (h.pull one _).scale (by unfold cost; positivity))
      ((cost_sum.mul_right (defect u 1)).congr fun n => by
        unfold f
        rw [Function.comp_apply, defect_smul h.weak (h.pull one _).obs, h.periods])
  apply hx
  refine hn _ (h.trapped hz hx hnul) _ (Real.sqrt |C|) (fun n => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hb := bd n
  unfold f at hb
  rw [Pi.smul_apply, rform_smul, pull_form, Pi.one_apply, rform_one,
    cost, one_div, inv_mul_le_iff₀ (by positivity), mul_comm _ C] at hb
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)))
  exact Finset.single_le_sum (f := fun i => ‖(F.wt j 0 (n * L) z *ᵥ x) i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Seam

end Trap
open Trap

-- end internal

variable {F : Flow d ι} {A : Set (X d)} {L j k : ℝ}

/-- No defect for approximate periodic weakly null sequences when there
is no trapped polarization with at most linear growth at periods. -/
public theorem Flow.NoPoly.small (h : F.NoPoly A L j)
    (hr : F.Reg 24 univ) (hL : 0 < L)
    (hp : Function.Periodic F.p L) (hb : Function.Periodic F.b L)
    {u f : ℋ (ℝ → V d ι)} {g : ℋ (ℝ → Symb d (EndMat ι))}
    (hg : F.SignOn (Icc 0 L) g)
    (hc : Ev ((H d ι).ContOn j u (Icc 0 L)))
    (he : Ev (Eqn (Icc 0 L) g u f))
    (hw : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Weak (H d ι) j (u t))
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Small (H d ι) j (f t))
    (hj : Small (H d ι) j (u L - u 0))
    (ho : ∀ χ, Test χ → Disjoint (tsupport χ) (closure (cell A)) →
      ∀ t ∈ Icc 0 L, Small (H d ι) j (localize χ (u t))) :
    ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Small (H d ι) j (u t) := /-impl-/ by
  have law (r : ℋ ℝ) (t) (hcv : Cv r t) (hrt : Ev (r ∈ Icc 0 L)) :
      Law F j 0 t (u 0) (u r) := by
    have hs : Ev (uIcc 0 r ⊆ Icc 0 L) := hrt.mono fun h =>
      ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr hL.le) h
    have inc (s : ℋ ℝ) (ht : Ev (s ∈ uIcc 0 r)) : Ev (s ∈ Icc 0 L) := by
      evt [ht, hs]; exact hs ht
    refine law_of_eqn (u := u) (g := g) (f := f) isOpen_univ hr cv_const hcv
      (subset_univ _) ?_ ?_ (fun _ h => hw _ (inc _ h))
      (fun _ h => hf _ (inc _ h)) (fun _ _ h => hg _ _ (inc _ h))
    · evt [hc, hs]; exact hc.mono hs
    · evt [he, hs]; exact fun i k t ht => (he i k t (hs ht)).mono hs
  have period := law L L cv_const (Ev.all (right_mem_Icc.mpr hL.le))
  have seam : Seam F A L j (up j (u 0)) := by
    refine ⟨hr, hp, hb, hL, period.left.up, fun a ha => ?_, fun χ hχ hd t ht => ?_⟩
    · rw [← period.pull a ha]
      exact defect_congr period.right.up (hj.up.congr (Ev.all (up_sub ..))) ha
    · have hl := law t t cv_const (Ev.all ht)
      rw [← hl.pull _ (patch_pos hχ).obs]
      exact (defect_cut hl.right hχ one.obs).symm.trans
        (defect_of_small (ho χ hχ hd t ht).up one.obs)
  have hz := seam.vanishes h
  intro r hrt
  obtain ⟨t, _, hcv⟩ := exists_cv_mem isCompact_Icc hrt
  have hl := law r t hcv hrt
  have he := (hl.pull _ one.obs).trans (defect_of_small hz (seam.pull one _).obs)
  simpa only [zero_add] using Small.up_iff.mp ((defect_one_zero_iff hl.right.up).mp he)

-- begin internal

section
open scoped Matrix.Norms.Elementwise

/-! ## Three-term Sobolev regularizer -/
namespace Buffer
omit [DecidableEq ι]
open Real

omit [Fintype ι] in section

def mult (r : ℝ → ℝ) : V d ι →ₗ[ℂ] V d ι where
  toFun x i k := r (wt k) • x i k
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' z x := funext fun i => funext fun k => smul_comm (r (wt k)) z (x i k)

lemma mult_apply (r : ℝ → ℝ) (x : V d ι) (i k) :
    mult r x i k = r (wt k) • x i k := rfl

lemma up_apply (t : ℝ) (x : V d ι) (i k) :
    up t x i k = wt k ^ t • x i k := rfl

lemma wt_pos (k : Z d) : 0 < wt k := (tor d).w_pos k

end

lemma op {r : ℝ → ℝ} {a b C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w : ℝ, 1 ≤ w → |r w| ≤ C * w ^ (a-b)) :
    (H d ι).Op a (H d ι) b (mult r) C := by
  refine ⟨fun _ _ => map_add .., fun _ _ _ => map_smul ..,
    fun {x R} hx => ⟨⟨mul_nonneg hc hx.nonneg, fun s => ?_⟩, fun _ => trivial⟩⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.sums s) (sq_nonneg C))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun (i, k) _ => ?_
  change (wt k ^ b * ‖r (wt k) • x i k‖)^2 ≤ C^2 * (wt k ^ a * ‖x i k‖)^2
  have hw := wt_pos k
  rw [norm_smul, norm_eq_abs, ← mul_pow]
  gcongr ?_ ^ 2
  calc
    _ ≤ wt k ^ b * ((C * wt k ^ (a-b)) * ‖x i k‖) := by
      gcongr
      exact h _ ((tor d).one_le k)
    _ = _ := by rw [rpow_sub hw]; field_simp

/-- Divide by `N * (Λ^(-e) + K*Λ^(-δ) + α*Λ^δ)`.

A band-pass buffer for detecting regularity at the edge. Test at level j:
take δ small (>0), e even smaller (or zero). Take K large to suppress the
bottom; take α tiny and eventually send it to zero, leaving in high
frequencies the slightly upgraded norm j+e. The optional normalization
N costs nothing in the algebra and lets us work throughout with the
original fixed solution (no need to rescale it). -/
structure Recipe where
  e : ℝ
  δ : ℝ
  K : ℝ
  α : ℝ
  N : ℝ

namespace Recipe
variable (p : Recipe)

/-- Divide by N times a three-term sum of power weights. -/
def weight (w : ℝ) :=
  (p.N * (w ^ (-p.e) + p.K * w ^ (-p.δ) + p.α * w ^ p.δ))⁻¹

abbrev smooth : V d ι →ₗ[ℂ] V d ι := mult p.weight

structure Valid : Prop where
  lo : 0 ≤ p.e
  hi : p.e < p.δ
  tiny : p.δ ≤ 1
  big : 0 < p.K
  nn : 0 ≤ p.α
  norm : 1 ≤ p.N

def c : Fin 3 → ℝ := ![p.N, p.N * p.K, p.N * p.α]
def r : Fin 3 → ℝ := ![-p.e, -p.δ, p.δ]

lemma weight_sum (w) : p.weight w = (∑ i, p.c i * w ^ p.r i)⁻¹ := by
  rw [weight, mul_add, mul_add, ← mul_assoc p.N p.K, ← mul_assoc p.N p.α,
    Fin.sum_univ_three]; rfl

namespace Valid
variable {p} (h : p.Valid)
include h

lemma npos : 0 < p.N := lt_of_lt_of_le zero_lt_one h.norm

lemma c_nn : ∀ i, 0 ≤ p.c i := by
  intro i; fin_cases i
  · exact h.npos.le
  · exact mul_nonneg h.npos.le h.big.le
  · exact mul_nonneg h.npos.le h.nn

lemma r_bd (i) : |p.r i| ≤ p.δ := by
  have he : |-p.e| ≤ p.δ := by rw [abs_neg, abs_of_nonneg h.lo]; exact h.hi.le
  have hd : |p.δ| ≤ p.δ := (abs_of_nonneg (h.lo.trans h.hi.le)).le
  have hd' : |-p.δ| ≤ p.δ := by simpa using hd
  fin_cases i
  · exact he
  · exact hd'
  · exact hd

lemma pos {w : ℝ} (hw : 0 < w) : 0 < p.weight w := by
  have hn := h.npos
  have hK := h.big
  have hk := h.nn
  unfold weight
  positivity

lemma identity {w : ℝ} (hw : 0 < w) : p.weight w * (∑ i, p.c i * w ^ p.r i) = 1 := by
  have hp := h.pos hw
  rw [weight_sum, inv_pos] at hp
  exact (p.weight_sum w).symm ▸ inv_mul_cancel₀ hp.ne'

lemma part (i) {w : ℝ} (hw : 0 < w) : p.weight w * (p.c i * w ^ p.r i) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => p.c j * w ^ p.r j)
    (fun j _ => mul_nonneg (h.c_nn j) (by positivity)) (Finset.mem_univ i))
    (h.pos hw).le).trans_eq (h.identity hw)

lemma bound (i) {a b C : ℝ} (hab : b ≤ a + p.r i) (hc : 0 < C) (hi : C ≤ p.c i) :
    (H d ι).Op a (H d ι) b p.smooth C⁻¹ := by
  refine op (by positivity) (fun w hw => ?_)
  have hw' : 0 < w := by positivity
  rw [abs_of_pos (h.pos hw')]
  calc
    _ ≤ (C * w ^ p.r i)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hi (by positivity)) (h.pos hw').le) (h.part i hw')
    _ ≤ _ := by
      rw [mul_inv, ← rpow_neg hw'.le]
      gcongr
      linarith only [hab]

lemma base {a b} (hab : b + p.e ≤ a) :
    (H d ι).Op a (H d ι) b p.smooth 1 := by
  rw [← inv_one]
  refine h.bound 0 ?_ zero_lt_one h.norm
  exact (le_sub_iff_add_le.mpr hab : b ≤ a - p.e)

lemma low {a b} (hab : b + p.δ ≤ a) :
    (H d ι).Op a (H d ι) b p.smooth p.K⁻¹ :=
  h.bound 1 (le_sub_iff_add_le.mpr hab : b ≤ a - p.δ) h.big
    (le_mul_of_one_le_left h.big.le h.norm)

lemma gain {a b} (hk : 0 < p.α) (hab : b ≤ a + p.δ) :
    (H d ι).Op a (H d ι) b p.smooth p.α⁻¹ :=
  h.bound 2 hab hk (le_mul_of_one_le_left h.nn h.norm)

end Valid

def term (i) (x : V d ι) := (p.c i : ℂ) • up (p.r i) x

omit [Fintype ι] in section

lemma commute (i) (x : V d ι) :
    p.smooth (p.term i x) = p.term i (p.smooth x) := by
  funext j k
  simp only [smooth, term, mult_apply, Pi.smul_apply, up_apply, Complex.coe_smul, smul_smul]
  rw [mul_comm (p.weight _), mul_assoc]

lemma Valid.inverse {p} (h : Valid p) (x : V d ι) :
    ∑ i, p.term i (p.smooth x) = x := by
  funext j k
  simp only [term, Finset.sum_apply, Pi.smul_apply, up_apply, smooth, mult_apply,
    Complex.coe_smul, smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul]
  rw [mul_comm, h.identity (wt_pos k), one_smul]

lemma smooth_term (i) (x : V d ι) :
    p.smooth (p.term i x) = mult (fun w => p.weight w * (p.c i * w ^ p.r i)) x := by
  funext j k
  simp only [smooth, term, mult_apply, Pi.smul_apply, up_apply, Complex.coe_smul, smul_smul]

end

lemma Valid.piece {p} (h : Valid p) (a : ℝ) (i) :
    (H d ι).Op a (H d ι) a (fun x => p.smooth (p.term i x)) 1 := by
  simp_rw [smooth_term]
  refine op zero_le_one fun w hw => ?_
  have hp : 0 < w := by positivity
  have hc := h.c_nn i
  have hh := h.pos hp
  rw [abs_of_nonneg (by positivity), sub_self, rpow_zero, mul_one]
  exact h.part i hp

lemma Valid.error {p} (h : Valid p) (Q : V d ι → V d ι) {j b M : ℝ}
    (hq : (H d ι).Op (j-1) (H d ι) b Q M) {x y}
    (hy : (H d ι).Has j y) (he : p.smooth x = y) :
    p.smooth (Q x) - Q y =
      ∑ i, p.smooth (p.term i (up (-p.r i) (Q (up (p.r i) y)) - Q y)) := by
  have hr (i) : (H d ι).Has (j-1) (up (p.r i) y) :=
    (op_up ..).has (hy.lower (by linarith only [le_abs_self (p.r i), h.r_bd i, h.tiny]))
  have ht (i) : (H d ι).Has (j-1) (p.term i y) := (hr i).smul _
  have ht' : ∑ i, p.term i y = x := he ▸ h.inverse x
  have hu : ∑ i, p.smooth (p.term i (Q y)) = Q y := by
    simp only [p.commute _ (Q y), h.inverse]
  calc
    _ = p.smooth (Q (∑ i, p.term i y)) - ∑ i, p.smooth (p.term i (Q y)) := by rw [ht', hu]
    _ = _ := by
      rw [hq.sum (fun i _ => ht i), map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← map_sub]
      unfold term
      rw [hq.smul _ (hr i), up_sub, up_up, add_neg_cancel, up_zero, smul_sub]

end Recipe
open scoped Topology

/-- Filters in frequency with infinitesimal slope changes and large denominator
at low frequencies. -/
structure Thin (p : ℋ Recipe) : Prop where
  valid : Ev p.Valid
  tiny : Cv p.δ 0
  big : Cv p.K⁻¹ 0

namespace Thin
variable {p : ℋ Recipe} (h : Thin p)
include h

lemma exp_small (i : Fin 3) : Cv (p.r i) 0 :=
  squeeze_zero_norm' (h.valid.mono fun hv => by rw [Real.norm_eq_abs]; exact hv.r_bd i) h.tiny

lemma fixed {x : V d ι} (hx : (H d ι).Has k x) (hk : Ev (j + p.e ≤ k)) :
    Small (H d ι) j (p.smooth x) := by
  apply Small.iff_bd.mpr
  intro ε he
  let S := H d ι
  obtain ⟨R, hR⟩ := (hx.tendsto_cut.eventually (ge_mem_nhds (half_pos he))).exists
  have hd : S.Bd k (S.cut R x - x) (ε/2) := ((hx.cut R).sub hx).bd.mono hR
  obtain ⟨C, hc⟩ := hx.reg.fast_cut R (j+1)
  have hl := h.big.mul_const C
  rw [zero_mul] at hl
  evt [h.valid, hk, hl.eventually (ge_mem_nhds (half_pos he))] with hv hk hl
  have b₁ := (hv.base hk).bd hd
  rw [one_mul, map_sub] at b₁
  have b₂ := (hv.low (add_le_add_right hv.tiny j)).bd hc
  simpa only [S, sub_sub_cancel, add_halves] using (b₂.mono hl).sub b₁

lemma compact {x : ℝ → V d ι} (hx : (H d ι).ContOn k x (Icc 0 L))
    (hk : Ev (j + p.e ≤ k)) {r : ℋ ℝ} (hr : Ev (r ∈ Icc 0 L)) :
    Small (H d ι) j (p.smooth (x r)) := by
  obtain ⟨t, ht, hcv⟩ := exists_cv_mem isCompact_Icc hr
  apply Small.iff_lim.mpr
  refine ((hx t ht).comp (tendsto_nhdsWithin_iff.mpr ⟨hcv, hr⟩)).op_apply
    (K := fun i => (@p i).smooth) (C := 1) ?_
    (Small.iff_lim.mp (h.fixed (hx t ht).has hk))
  exact ((h.valid.and hk).mono fun h => h.1.base h.2)

/-- Commutator is small if conjugating Q by any infinitesimal
power gives a small error applied to the regularized data.
Indeed, after clearing the denominator the error separates into
the three terms; each term divided back through gives a bounded
multiplier. -/
lemma comm {x : ℋ (V d ι)} (hw : Weak (H d ι) j (p.smooth x))
    {Q : ℋ (V d ι → V d ι)} {b M : ℝ}
    (hq : Ev ((H d ι).Op (j-1) (H d ι) b Q M))
    (hs : ∀ r : ℋ ℝ, Cv r 0 → Small (H d ι) j
      (up (-r) (Q (up r (p.smooth x))) - Q (p.smooth x))) :
    Small (H d ι) j (p.smooth (Q x) - Q (p.smooth x)) := by
  have hc := fun i => (hs _ (h.exp_small i)).op (h.valid.mono fun hv => hv.piece j i)
  refine (((hc 0).add (hc 1)).add (hc 2)).congr ?_
  evt [h.valid, hq, hw.has] with hv hq hx
  have he := hv.error Q hq hx rfl
  rw [Fin.sum_univ_three] at he
  exact he.symm

lemma loc_comm {x : ℋ (V d ι)} (hw : Weak (H d ι) j (p.smooth x))
    {χ : X d → ℂ} (hχ : Test χ) :
    Small (H d ι) j (p.smooth (localize χ x) - localize χ (p.smooth x)) := by
  classical
  obtain ⟨M, hq⟩ := opM_std_bound (principal_space_diag (ι := ι) hχ).sym 0 (j-1)
  have eq : opM 0 (fun z => χ z.1 • 1) = localize (ι := ι) χ :=
    funext (opM_space_diag 0 χ)
  rw [eq] at hq
  exact h.comm hw hq (fun _ hr => small_shift_mul hw hχ hr)

end Thin

end Buffer

open Buffer

/-! ## Regularity upgrade

j: regularity reached (or approached from below).
k: target.

Test at j on the regularized solution (see `Recipe` above).
-/

/-- `upgrade` hypotheses, assuming regularity through all levels
strictly below j, with trapping test required just at j. -/
structure Edge (F : Flow d ι) (A : Set (X d)) (L j k : ℝ)
    (u f : ℝ → V d ι) (g : ℝ → Symb d (EndMat ι)) : Prop where
  le : j ≤ k
  pos : 0 < L
  reg : F.Reg 24 univ
  hp : Function.Periodic F.p L
  hb : Function.Periodic F.b L
  test : F.NoPoly A L j
  sign : F.SignOn (Icc 0 L) g
  eqn : Eqn (Icc 0 L) g u f
  err : (H d ι).ContOn k f (Icc 0 L)
  jump : (H d ι).Has k (u L - u 0)
  ext : Exterior A k u (Icc 0 L)
  below : ∀ a < j, (H d ι).ContOn a u (Icc 0 L)

namespace Edge
variable {u f : ℝ → V d ι} {g : ℝ → Symb d (EndMat ι)}
    (h : Edge F A L j k u f g)
include h

lemma envelope {p : Recipe} (hv : p.Valid) (hk : 0 < p.α) :
    (H d ι).ContOn j (fun t => p.smooth (u t)) (Icc 0 L) :=
  (hv.gain hk (sub_add_cancel j p.δ).ge).contOn
    (h.below _ (sub_lt_self j (hv.lo.trans_lt hv.hi)))

def residual (u f : ℝ → V d ι) (g : ℝ → Symb d (EndMat ι)) (p : Recipe) (t : ℝ) :=
  p.smooth (opM (1/2) (g t) (u t)) - opM (1/2) (g t) (p.smooth (u t)) + p.smooth (f t)

lemma eqn_smooth (p : Recipe) :
    Eqn (Icc 0 L) g (fun t => p.smooth (u t)) (residual u f g p) := by
  intro i n t ht
  beta_reduce
  rw [residual, ← add_assoc, add_sub_cancel, ← map_add]
  exact (h.eqn i n t ht).const_smul (p.weight (wt n))

/-- For bounded regularizations, all the small-error requirements
of the test are satisfied; in particular Q and localization
commute with the regularizer modulo small errors by the sign calculus. -/
lemma normalized_small {p : ℋ Recipe} (hp : Thin p) (he : Ev (j+p.e ≤ k)) (hk : Ev (0 < p.α))
    (hu : Ev (∀ t ∈ Icc 0 L, (H d ι).Bd j (p.smooth (u t)) 1)) :
    ∀ r : ℋ ℝ, Ev (r ∈ Icc 0 L) → Small (H d ι) j (p.smooth (u r)) := by
  have hw (r : ℋ ℝ) (hr : Ev (r ∈ Icc 0 L)) : Weak (H d ι) j (p.smooth (u r)) :=
    Weak.of_small ⟨1, (hu.and hr).mono fun h => h.1 _ h.2⟩
      (hp.compact (j := j-2) (h.below (j-1) (sub_lt_self _ one_pos))
        (hp.valid.mono fun hv => by linarith only [hv.hi, hv.tiny]) hr)
  refine h.test.small h.reg h.pos h.hp h.hb
    (u := fun t => p.smooth (u t)) h.sign
    ((hp.valid.and hk).mono (fun hk => h.envelope hk.1 hk.2))
    (Ev.all (h.eqn_smooth p)) hw ?_ ?_ ?_
  · intro r hr
    obtain ⟨t, _, hc⟩ := exists_cv_mem isCompact_Icc hr
    obtain ⟨_, hs⟩ := h.sign r t hr hc
    obtain ⟨_, hq⟩ := opM_std_bound hs.sym (1/2) (j-1)
    exact (hp.comm (hw _ hr) hq (fun _ hd => hs.small_shift (hw _ hr) hd)).add
      (hp.compact h.err he hr)
  · exact (hp.fixed h.jump he).congr (Ev.all (map_sub ..))
  · intro χ hχ hd t ht
    exact ((hp.fixed ((h.ext χ hχ hd) t ht).has he).sub
      (hp.loc_comm (hw t (Ev.all ht)) hχ)).congr (Ev.all (sub_sub_cancel ..))

/-- All normalized regularizations (with these δ and K) are ε-small. -/
def Wins (u : ℝ → V d ι) (j k L δ ε : ℝ) : Prop :=
  ∀ p : Recipe, p.δ = δ → p.K⁻¹ = δ → p.Valid → j+p.e ≤ k → 0 < p.α →
    (∀ t ∈ Icc 0 L, (H d ι).Bd j (p.smooth (u t)) 1) →
    ∀ t ∈ Icc 0 L, (H d ι).Bd j (p.smooth (u t)) ε

/-- Therefore some δ and K=1/δ force any normalized
regularization to be ε-small. -/
lemma wins {ε} (he : 0 < ε) : ∃ δ ∈ Ioc 0 1, Wins u j k L δ ε := by
  unfold Wins
  by_contra! bad
  choose p hδ hK hv hs hk hu t ht hb using fun n : ℕ =>
    bad (1 / ((n : ℝ)+1)) ⟨by positivity, (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have hc : Cv (1 / ((Cur.n : ℝ)+1)) 0 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp follows_n
  have hp : Thin (p Cur.n) :=
    ⟨Ev.all (hv _), hc.congr_ev (Ev.all (hδ _).symm), hc.congr_ev (Ev.all (hK _).symm)⟩
  have hsmall := h.normalized_small hp (Ev.all (hs _)) (Ev.all (hk _)) (Ev.all (hu _))
    (t Cur.n) (Ev.all (ht _))
  exact Ev.not_iff.mp (Ev.all (hb _)) (Small.iff_bd.mp hsmall ε he)

/-- By scaling, even without normalization. -/
lemma scaled {δ ε} (he : ε < 1) (hw : Wins u j k L δ ε) (p : Recipe)
    (hv : p.Valid) (hd : p.δ = δ) (hK : p.K⁻¹ = δ)
    (hs : j+p.e ≤ k) (hk : 0 < p.α) :
    ∀ t ∈ Icc 0 L, (H d ι).Bd j (p.smooth (u t)) ε := by
  have hc := h.envelope hv hk
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.pos.le) hc.norm
  let N := (H d ι).norm j (p.smooth (u t))
  have bn (s) (hs : s ∈ Icc 0 L) : (H d ι).Bd j (p.smooth (u s)) N :=
    (hc s hs).has.bd.mono (hm hs)
  rcases le_total N 1 with hn | hn
  · exact hw p hd hK hv hs hk (fun s ht => (bn s ht).mono hn)
  let q := { p with N := N * p.N }
  have hp : q.Valid := { hv with norm := one_le_mul_of_one_le_of_one_le hn hv.norm }
  have eq (x : V d ι) : q.smooth x = ((N⁻¹ : ℝ) : ℂ) • p.smooth x := by
    funext i n
    simp only [Pi.smul_apply, q, Recipe.smooth, mult_apply, Recipe.weight, mul_assoc,
      mul_inv, Complex.coe_smul, smul_smul]
  have hn' : 0 < N := zero_lt_one.trans_le hn
  have hnorm : ‖((N⁻¹ : ℝ) : ℂ)‖ * N = 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn'.ne']
  exfalso
  have hb := (hw q hd hK hp hs hk (fun s hs => by
    rw [eq, ← hnorm]; exact (bn s hs).smul _) t ht).norm_le
  rw [eq, (hc t ht).has.norm_smul, hnorm] at hb
  exact he.not_ge hb

open scoped Topology

/-- Thus also if α=0 (take α to zero, Fatou on sequences). -/
lemma limit_α {δ ε} (he : ε < 1) (hw : Wins u j k L δ ε) (p : Recipe)
    (hv : p.Valid) (hd : p.δ = δ) (hK : p.K⁻¹ = δ) (hs : j+p.e ≤ k)
    (t) (ht : t ∈ Icc 0 L) :
    (H d ι).Bd j (p.smooth (u t)) ε := by
  let q (v : ℝ) := { p with α := p.α + v }
  have hb (v) (vl : 0 < v) := h.scaled he hw (q v)
    { hv with nn := add_nonneg hv.nn vl.le } hd hK hs
    (add_pos_of_nonneg_of_pos hv.nn vl) t ht
  refine ⟨⟨(hb 1 zero_lt_one).nonneg, fun s => ?_⟩, fun _ => trivial⟩
  have hc (w : ℝ) (hw : 0 < w) :
      Tendsto (fun v => (q v).weight w) (𝓝[>] 0) (𝓝 (p.weight w)) := by
    have hd := hv.pos hw
    rw [Recipe.weight, inv_pos] at hd
    have hk : Tendsto (fun v => (q v).α) (𝓝[>] 0) (𝓝 p.α) := by
      simpa only [add_zero, q, id_eq] using
        (tendsto_const_nhds (x := p.α)).add (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (hk.mul tendsto_const_nhds))).inv₀ hd.ne'
  have hh : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  refine le_of_tendsto ?_ (hh.mono fun v vl => (hb v vl).sums s)
  refine tendsto_finsetSum s fun (i, m) _ =>
    (tendsto_const_nhds.mul ((hc _ (wt_pos m)).smul tendsto_const_nhds).norm).pow 2

/-- Removing the high-frequency cutoff, reconstruct a sum of
a small piece (at r=j+e) and a continuous piece (extra smoothing δ).
This yields upgrading by interpolation as well as continuous
regularity exactly at the endpoint. -/
lemma approx {ε} (hp : 0 < ε) (he : ε < 1) :
    ∃ r ≥ j, r ≤ k ∧ (j < k → j < r) ∧
    ∃ v, (H d ι).ContOn r v (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L, (H d ι).Bd r (u t - v t) ε := by
  obtain ⟨δ, ⟨hd, hd'⟩, win⟩ := h.wins hp
  let p : Recipe := ⟨min (δ/4) (k-j), δ, δ⁻¹, 0, 1⟩
  have hm : p.e ≤ δ/4 := min_le_left ..
  have hv : p.Valid :=
    ⟨le_min (by positivity) (sub_nonneg.mpr h.le), hm.trans_lt (by linarith only [hd]),
      hd', inv_pos.mpr hd, le_rfl, le_rfl⟩
  let r := j+p.e
  have hs : r ≤ k := by
    have : p.e ≤ k-j := min_le_right ..
    unfold r
    linarith only [this]
  refine ⟨r, le_add_of_nonneg_right hv.lo, hs,
    fun hj => lt_add_of_pos_right _ (lt_min (by positivity) (sub_pos.mpr hj)),
    fun t => p.term 1 (p.smooth (u t)), ?_, ?_⟩
  · refine ((op_up r (-δ)).contOn ((hv.base le_rfl).contOn
      (h.below _ (by unfold r; linarith only [hm, hd])))).smul continuousOn_const
  · intro t ht
    have bd := h.limit_α he win p hv rfl (inv_inv δ) hs t ht
    have inv := hv.inverse (u t)
    have hz (x : V d ι) : p.term 2 x = 0 := by
      rw [Recipe.term, show p.c 2 = 0 from mul_zero _, Complex.ofReal_zero, zero_smul]
    rw [Fin.sum_univ_three, hz, add_zero] at inv
    rw [← eq_sub_iff_add_eq.mpr inv, Recipe.term, show p.c 0 = 1 from rfl,
      Complex.ofReal_one, one_smul]
    have op := op_up (d := d) (ι := ι) r (-p.e)
    rw [show r + -p.e = j by unfold r; ring] at op
    simpa only [one_mul] using! op.bd bd

lemma bounded :
    ∃ r ≥ j, r ≤ k ∧ (j < k → j < r) ∧
      ∃ C, ∀ t ∈ Icc 0 L, (H d ι).Bd r (u t) C := by
  obtain ⟨r, hr, hle, hl, v, hv, he⟩ := h.approx (ε := 1/2) (by norm_num) (by norm_num)
  obtain ⟨C, hc⟩ := hv.bounded isCompact_Icc
  exact ⟨r, hr, hle, hl, 1/2+C, fun t ht => by
    simpa only [sub_add_cancel] using (he t ht).add (hc t ht)⟩

lemma cont : (H d ι).ContOn j u (Icc 0 L) := by
  obtain ⟨r, hr, _, _, _, hb⟩ := h.bounded
  have has := fun t ht => ((hb t ht).lower hr).has
  intro t ht
  refine ⟨has t ht, eventually_nhdsWithin_of_forall has, ?_⟩
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall
    (fun _ => ha.trans_le ((H d ι).norm_nonneg ..)), fun ε hp => ?_⟩
  obtain ⟨τ, hτ, hτε⟩ := exists_between (show 0 < min (ε/3) 1 by positivity)
  rw [lt_min_iff] at hτε
  obtain ⟨r, hr, _, _, v, hv, he⟩ := h.approx hτ hτε.2
  filter_upwards [self_mem_nhdsWithin, (hv t ht).tendsto.eventually (ge_mem_nhds hτ)]
    with x hx hd
  have bd := (((hv x hx).has.sub (hv t ht).has).bd.mono hd).add ((he x hx).sub (he t ht))
  rw [show v x - v t + (u x - v x - (u t - v t)) = u x - u t by abel] at bd
  exact (bd.lower hr).norm_le.trans_lt (by linarith only [hτε.1])

lemma more (hj : j < k) :
    ∃ r > j, r ≤ k ∧ (H d ι).ContOn r u (Icc 0 L) := by
  obtain ⟨s, _, hs, hl, C, hb⟩ := h.bounded
  obtain ⟨r, hr, hlt⟩ := exists_between (hl hj)
  have has := fun t ht => ((hb t ht).lower hlt.le).has
  refine ⟨r, hr, hlt.le.trans hs, fun t ht =>
    ⟨has t ht, eventually_nhdsWithin_of_forall has, ?_⟩⟩
  apply tendsto_of_follows
  intro x hx
  have hm : Ev (x ∈ Icc 0 L) := hx.eventually self_mem_nhdsWithin
  have sm : Small (H d ι) j (u x - u t) :=
    ⟨hm.mono (fun hx => ((has x hx).sub (has t ht)).lower hr.le),
      (h.cont t ht).tendsto.comp hx⟩
  exact (sm.interp ⟨C+C, hm.mono fun hx => (hb _ hx).sub (hb _ ht)⟩ hlt).norm

end Edge
end

-- end internal

/-- Regularity improvement up to the level allowed by dynamics,
jump, source and exterior regularity. -/
public theorem Flow.upgrade (hr : F.Reg 24 univ) (hL : 0 < L)
    (hp : Function.Periodic F.p L) (hb : Function.Periodic F.b L)
    (h : ∀ r ∈ Icc j k, F.NoPoly A L r)
    {u f : ℝ → V d ι} {g : ℝ → Symb d (EndMat ι)}
    (hg : F.SignOn (Icc 0 L) g)
    (hc : (H d ι).ContOn j u (Icc 0 L))
    (he : Eqn (Icc 0 L) g u f)
    (hf : (H d ι).ContOn k f (Icc 0 L))
    (hj : (H d ι).Has k (u L - u 0))
    (ho : Exterior A k u (Icc 0 L)) :
    (H d ι).ContOn k u (Icc 0 L) := /-impl-/ by
  rcases le_total k j with hkj | hjk
  · exact hc.lower hkj
  let S := {r | r ≤ k ∧ (H d ι).ContOn r u (Icc 0 L)}
  have hn : S.Nonempty := ⟨j, hjk, hc⟩
  have hk : k ∈ upperBounds S := fun _ h => h.1
  have hmem : sSup S ∈ Icc j k :=
    ⟨le_csSup (s := S) ⟨_, hk⟩ ⟨hjk, hc⟩, csSup_le hn hk⟩
  have edge : Edge F A L (sSup S) k u f g := by
    refine ⟨hmem.2, hL, hr, hp, hb, h _ hmem, hg, he, hf, hj, ho, fun r hl => ?_⟩
    obtain ⟨_, ⟨_, hc⟩, hlt⟩ := exists_lt_of_lt_csSup hn hl
    exact hc.lower hlt.le
  apply edge.cont.lower
  by_contra! bad
  obtain ⟨_, hlt, hle, hc⟩ := edge.more bad
  exact hlt.not_ge (le_csSup (s := S) ⟨_, hk⟩ ⟨hle, hc⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
