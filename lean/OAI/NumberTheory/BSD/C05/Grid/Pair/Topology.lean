module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Large
public import OAI.NumberTheory.BSD.C04.Herm.Topology
import Mathlib.Algebra.Order.Star.Real

/-!
# Topology and positivity for double widths and faces

In particular rational widths are dense, and widths are bounded above by
their norm times the identity; hence a simple polynomial capacity bound.
-/

public section

namespace OAI.NumberTheory.BSD.C05

open Set Filter Topology

variable {ι κ σ : Bool → Type}

namespace DWidth

section

variable {X : Type*} [TopologicalSpace X]

theorem continuous_pair {A : X → Herm (ι false) ℝ} {B : X → Herm (ι true) ℝ}
    (h : Continuous A) (h' : Continuous B) :
    Continuous (fun x => pair (A x) (B x)) :=
  continuous_pi fun | false => h | true => h'

theorem continuous_single (b) :
    Continuous (single b : Herm (ι b) ℝ → DWidth ι) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = b
  · subst i; simp only [single_same]; exact continuous_id
  · simp only [single_ne h]; exact continuous_const

theorem continuous_pad (i : DInc ι κ) : Continuous (fun W : DWidth ι => W.pad i) :=
  continuous_pi fun b => (Herm.continuous_pad (i b)).comp (continuous_apply b)

theorem continuous_res (i : DInc ι κ) : Continuous (fun W : DWidth κ => W.res i) :=
  continuous_pi fun b => (Herm.continuous_res (i b)).comp (continuous_apply b)

theorem continuous_block {U : X → DWidth ι} {V : X → DWidth κ}
    (h : Continuous U) (h' : Continuous V) :
    Continuous (fun x => (U x).block (V x)) :=
  continuous_pi fun b => Herm.continuous_block ((continuous_apply b).comp h)
    ((continuous_apply b).comp h')

end

variable [∀ i, Finite (ι i)] {U W : DWidth ι}

theorem continuous_lift (e : DEmb ι κ) : Continuous (fun W : DWidth ι => W.lift e) :=
  (liftLin e).continuous_of_finiteDimensional

theorem continuous_det : Continuous (det : DWidth ι → ℝ) :=
  (Herm.continuous_det.comp (continuous_apply false)).mul
    (Herm.continuous_det.comp (continuous_apply true))

theorem continuous_delta : Continuous (delta : DWidth ι → ℝ) :=
  (Herm.continuous_delta.comp (continuous_apply false)).mul
    (Herm.continuous_delta.comp (continuous_apply true))

theorem dense_rational : Dense {W : DWidth ι | W.Rational} := by
  let S := {W : DWidth ι | W.Rational}
  refine propagate (fun W => W ∈ closure S) ?_ (subset_closure (show (0 : DWidth ι) ∈ S from rational_zero))
  intro W w t hw
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.add
    (continuous_const (y := t • w.cost)))) hw
  intro U hu
  exact Rat.denseRange_cast.induction_on t
    (p := fun r => U + r • w.cost ∈ closure S)
    (isClosed_closure.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    (fun r => subset_closure ((show U.Rational from hu).add (w.rational_cost.smul r)))

theorem PD.delta_pos (h : W.PD) : 0 < W.delta :=
  mul_pos (h false).delta_pos (h true).delta_pos

theorem delta_pos_iff : 0 < W.delta ↔ W.PD :=
  ⟨fun h => by_contra fun hn => h.ne' (delta_of_not hn), PD.delta_pos⟩

theorem delta_nonneg (W : DWidth ι) : 0 ≤ W.delta :=
  mul_nonneg (Herm.delta_nonneg _) (Herm.delta_nonneg _)

theorem delta_mono : Monotone (delta : DWidth ι → ℝ) := by
  simpa only [show (⊥ : DFace ι).cap = delta from funext DFace.cap_bot]
    using (⊥ : DFace ι).cap_mono

theorem isOpen_PD : IsOpen {W : DWidth ι | W.PD} := by
  simp_rw [← delta_pos_iff]
  exact isOpen_lt continuous_const continuous_delta

theorem PD.eventually (h : W.PD) : ∀ᶠ V in 𝓝 W, V.PD :=
  isOpen_PD.mem_nhds h

section
omit [∀ i, Finite (ι i)]

theorem pd_one : (1 : DWidth ι).PD := fun _ => Herm.pd_one

theorem PD.mono (h : U.PD) (hle : U ≤ W) : W.PD :=
  fun i => (h i).mono (hle i)

theorem PD.add_nonneg (h : U.PD) (hw : 0 ≤ W) : (U + W).PD :=
  fun i => (h i).add_nonneg (hw i)

theorem PD.smul (h : W.PD) {r : ℝ} (hr : 0 < r) : (r • W).PD :=
  fun i => (h i).smul hr

end

theorem PD.eventually_smul_sub (h : W.PD) (U : DWidth ι) :
    ∀ᶠ t : ℝ in atTop, (t • W - U).PD :=
  eventually_all.mpr fun i => (h i).eventually_smul_sub (U i)

theorem PD.eventually_le_smul (h : W.PD) (U : DWidth ι) :
    ∀ᶠ t : ℝ in atTop, U ≤ t • W :=
  eventually_all.mpr fun i => (h i).eventually_le_smul (U i)

theorem PD.exists_le_smul (h : W.PD) (U : DWidth ι) :
    ∃ t : ℝ, 0 < t ∧ U ≤ t • W :=
  ((eventually_gt_atTop _).and (h.eventually_le_smul U)).exists

theorem PD.tendsto_smul (h : W.PD) :
    Tendsto (fun t : ℝ => t • W) atTop atTop :=
  tendsto_atTop.mpr h.eventually_le_smul

theorem le_smul_one {r : ℝ} (h : ‖W‖ ≤ r) : W ≤ r • (1 : DWidth ι) :=
  fun i => (W i).le_norm_smul_one.trans (smul_le_smul_of_nonneg_right
    ((norm_le_pi_norm W i).trans h) Herm.pd_one.nonneg)

theorem le_norm_smul_one (W : DWidth ι) : W ≤ ‖W‖ • (1 : DWidth ι) :=
  le_smul_one le_rfl

theorem PD.exists_cost (h : W.PD) (hr : W.Rational) :
    ∃ p : DFace ι, p.Point ∧ p.cost = W := by
  obtain ⟨p, hp⟩ := (DFace.bot_pd_iff.mpr h).exists_critical hr
  exact ⟨_, DFace.critical_bot.mp hp⟩

end DWidth

theorem DIso.continuous_joinWidth [∀ i, Finite (ι i)] [∀ i, Finite (κ i)]
    (s : DIso (DSum ι κ) σ) {X : Type*} [TopologicalSpace X]
    {U : X → DWidth ι} {V : X → DWidth κ}
    (h : Continuous U) (h' : Continuous V) :
    Continuous (fun x => s.joinWidth (U x) (V x)) :=
  ((DWidth.continuous_lift _).comp h).add ((DWidth.continuous_lift _).comp h')

namespace DFace

variable [∀ i, Finite (ι i)]
variable {f : DFace ι} {U W : DWidth ι}

theorem continuous_eff (f : DFace ι) : Continuous f.eff :=
  f.effLin.continuous_of_finiteDimensional

theorem continuous_val (f : DFace ι) : Continuous f.val := by
  rw [funext f.val_eq_det]
  exact continuous_const.mul (DWidth.continuous_det.comp f.continuous_eff)

theorem continuous_cap (f : DFace ι) : Continuous f.cap := by
  rw [funext f.cap_eq_delta]
  exact continuous_const.mul (DWidth.continuous_delta.comp f.continuous_eff)

theorem isOpen_PD (f : DFace ι) : IsOpen {W | f.PD W} :=
  DWidth.isOpen_PD.preimage f.continuous_eff

theorem PD.eventually (h : f.PD W) : ∀ᶠ V in 𝓝 W, f.PD V :=
  f.isOpen_PD.mem_nhds h

theorem PD.eventually_smul_sub (h : f.PD W) (U : DWidth ι) :
    ∀ᶠ t : ℝ in atTop, f.PD (t • W - U) :=
  (h.eff.eventually_smul_sub (f.eff U)).mono fun _ h' => by
    rw [← pd_eff, eff_sub, eff_smul]; exact h'

theorem cap_le_norm (f : DFace ι) (W : DWidth ι) :
    f.cap W ≤ ‖W‖ ^ f.dim * f.b := by
  refine (f.cap_mono W.le_norm_smul_one).trans_eq ?_
  rw [cap_smul _ (norm_nonneg _), cap_one]

/-- Capacity can be approached from above by widths positive definite on
the tangent (and rational). -/
theorem exists_rational_cap_lt {c} (hc : f.cap W < c) :
    ∃ V, V.Rational ∧ (V - W).PD ∧ f.PD V ∧ f.cap V < c := by
  let S := {V : DWidth ι | (V - W).PD ∧ f.PD V ∧ f.cap V < c}
  have ho : IsOpen S :=
    (DWidth.isOpen_PD.preimage (continuous_id.sub continuous_const)).inter
      (f.isOpen_PD.inter (isOpen_lt f.continuous_cap continuous_const))
  suffices hs : S.Nonempty by
    obtain ⟨V,hV,hr⟩ := DWidth.dense_rational.inter_open_nonempty S ho hs
    exact ⟨V, hr, hV⟩
  let g := fun t : ℝ => t • (1 : DWidth ι) - (-W)
  have hg : Continuous (fun t => f.cap (g t)) :=
    f.continuous_cap.comp ((continuous_id.smul continuous_const).sub continuous_const)
  have gp {t} (ht : 0 < t) : (g t - W).PD := by
    simpa [g] using DWidth.pd_one.smul ht (ι := ι)
  obtain ⟨t, ht, hp⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (f.pd_one.eventually_smul_sub (-W))).exists
  by_cases h : f.cap (g t) < c
  · exact ⟨g t, gp ht, hp, h⟩
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  have hz : f.cap (g 0) < b := by simpa [g]
  obtain ⟨s, hs, he⟩ := intermediate_value_Ioo ht.le hg.continuousOn
    (show b ∈ Ioo _ _ from ⟨hz, hb'.trans_le (not_lt.mp h)⟩)
  exact ⟨g s, gp hs.1, cap_pos_iff.mp (((f.cap_nonneg W).trans_lt hb).trans_eq he.symm),
    he.trans_lt hb'⟩

theorem exists_large_b_lt {c} (hc : f.cap W < c) :
    ∃ p, f.Large W p ∧ p.b < c := by
  obtain ⟨_, hr, hpos, hV, hlt⟩ := exists_rational_cap_lt hc
  obtain ⟨p, h⟩ := hV.exists_critical hr
  exact ⟨p, h.large.anti (sub_nonneg.mp hpos.nonneg), h.cap.symm.trans_lt hlt⟩

theorem le_mul_cap_of_large {m x : ℝ} (hm : 0 ≤ m)
    (h : ∀ p, f.Large W p → x ≤ m * p.b) :
    x ≤ m * f.cap W := by
  rcases hm.eq_or_lt with he | hm
  · obtain ⟨p, hp⟩ := f.exists_large W
    simpa [← he] using h p hp
  rw [← div_le_iff₀' hm]
  by_contra! hn
  obtain ⟨p, hp, hlt⟩ := exists_large_b_lt hn
  exact hlt.not_ge ((div_le_iff₀' hm).mpr (h p hp))

end DFace
end OAI.NumberTheory.BSD.C05
