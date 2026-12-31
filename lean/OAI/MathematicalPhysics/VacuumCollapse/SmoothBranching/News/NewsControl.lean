module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linear operations and compact-time estimates for news
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter NP
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open SmoothBranching.Extensions

variable {f g : News} {k k' : ℕ} {w w' a b : ℝ} {p : V 4}

/-! ### Transverse tensors -/

namespace Power

def transverse (n : V 3) : Submodule ℝ (Mat 3 3) where
  carrier := {M | M.IsSymm ∧ M *ᵥ n = 0 ∧ M.trace = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, Matrix.zero_mulVec _, Matrix.trace_zero _ _⟩
  add_mem' := fun h k => ⟨h.1.add k.1, by rw [Matrix.add_mulVec, h.2.1, k.2.1, add_zero],
    by rw [Matrix.trace_add, h.2.2, k.2.2, add_zero]⟩
  smul_mem' := fun a _ h => ⟨h.1.smul _, by rw [Matrix.smul_mulVec, h.2.1, smul_zero],
    by rw [Matrix.trace_smul, h.2.2, smul_zero]⟩

lemma angular_at (hc : ContDiffAt ℝ ∞ f p) (hm : f p ∈ transverse (sp p)) :
    AngularAt f p :=
  ⟨hc, hm.1, hm.2.1, hm.2.2⟩

open MeasureTheory in
lemma integral_in {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (S : Submodule ℝ E) (F : T → E) (h : ∀ t, F t ∈ S) :
    (∫ t, F t ∂μ) ∈ S := by
  by_cases hi : Integrable F μ
  · have : IsClosed (S : Set E) := S.closed_of_finiteDimensional
    have e (x : E) : S.mkQL x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero _
    have z : ∀ t, S.mkQL (F t) = 0 := fun t => (e _).mpr (h t)
    rw [← e, ← S.mkQL.integral_comp_comm hi]
    simp only [z, integral_zero]
  · rw [integral_undef hi]; exact S.zero_mem

end Power

open Power

lemma AngularAt.mem (h : AngularAt f p) : f p ∈ transverse (sp p) :=
  ⟨h.symm, h.tangent, h.trace⟩

lemma Power.smooth_mem (h : Smooth f) (hp : p ∈ cyl) : f p ∈ transverse (sp p) :=
  (h.angular p hp).mem

/-! ### Linear operations -/

lemma AngularAt.zero : AngularAt 0 p :=
  angular_at contDiffAt_const (Submodule.zero_mem _)

lemma AngularAt.add (hf : AngularAt f p) (hg : AngularAt g p) : AngularAt (f + g) p :=
  angular_at (hf.cd.add hg.cd) (Submodule.add_mem _ hf.mem hg.mem)

lemma AngularAt.smul' {c : V 4 → ℝ} (hf : AngularAt f p)
    (hc : ContDiffAt ℝ ∞ c p) : AngularAt (c • f) p :=
  angular_at (hc.smul hf.cd) (Submodule.smul_mem _ (c p) hf.mem)

lemma AngularAt.smul (hf : AngularAt f p) (a : ℝ) : AngularAt (a • f) p :=
  hf.smul' (c := fun _ => a) contDiffAt_const

lemma Smooth.zero' : Smooth 0 :=
  ⟨fun _ _ => .zero, fun _ => rfl, fun _ => rfl⟩

lemma Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f + g) where
  angular _ hp := (hf.angular _ hp).add (hg.angular _ hp)
  degree p := congrArg₂ (· + ·) (hf.degree p) (hg.degree p)
  zero u := by rw [Pi.add_apply, hf.zero, hg.zero, add_zero]

lemma Smooth.smul' {c : V 4 → ℝ} (hf : Smooth f)
    (hc : ∀ p ∈ cyl, ContDiffAt ℝ ∞ c p)
    (he : ∀ p, c p = c (tx (p 0) (dir (sp p)))) : Smooth (c • f) where
  angular _ hp := (hf.angular _ hp).smul' (hc _ hp)
  degree p := congrArg₂ (· • ·) (he p) (hf.degree p)
  zero u := by rw [Pi.smul_apply', hf.zero, smul_zero]

lemma Smooth.smul (hf : Smooth f) (a : ℝ) : Smooth (a • f) :=
  hf.smul' (c := fun _ => a) (fun _ _ => contDiffAt_const) (fun _ => rfl)

lemma Smooth.neg (hf : Smooth f) : Smooth (-f) := by simpa using hf.smul (-1)
lemma Smooth.sub (hf : Smooth f) (hg : Smooth g) : Smooth (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Control.zero (ha : 0 ≤ a) : Control k w 0 a := by
  intro l _ p _
  rw [pds_zero, norm_zero, zero_mul]
  exact ha

lemma Control.mono (h : Control k w f a) (hab : a ≤ b) : Control k w f b :=
  fun l hl p hp => (h l hl p hp).trans hab

lemma Control.lower (h : Control k w f a) (hk : k' ≤ k) (hw : w' ≤ w) : Control k' w' f a :=
  fun l hl p hp => (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
      (add_le_add_left hw _)) (norm_nonneg _)).trans (h l (hl.trans hk) p hp)

lemma Control.add (hf : Control k w f a) (hg : Control k w g b)
    (sf : Smooth f) (sg : Smooth g) : Control k w (f + g) (a + b) := by
  intro l hl p hp
  have hl' : (l.length : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [pds_add ((sf.angular p hp).cd.of_le hl') ((sg.angular p hp).cd.of_le hl')]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)).trans ?_
  rw [add_mul]
  exact add_le_add (hf l hl p hp) (hg l hl p hp)

lemma Control.smul (hf : Control k w f a) (b : ℝ) : Control k w (b • f) (‖b‖ * a) := by
  intro l hl p hp
  rw [pds_const_smul, norm_smul, mul_assoc]
  gcongr
  exact hf l hl p hp

lemma Control.neg (hf : Control k w f a) : Control k w (-f) a := by simpa using hf.smul (-1)

lemma Control.sub (hf : Control k w f a) (hg : Control k w g b)
    (sf : Smooth f) (sg : Smooth g) : Control k w (f - g) (a + b) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg sf sg.neg

lemma Schwartz.zero' : Schwartz 0 := ⟨.zero', fun _ _ => ⟨0, .zero le_rfl⟩⟩

lemma Schwartz.add (hf : Schwartz f) (hg : Schwartz g) : Schwartz (f + g) := by
  refine ⟨hf.toSmooth.add hg.toSmooth, fun k w => ?_⟩
  obtain ⟨_, cf⟩ := hf.rapid k w
  obtain ⟨_, cg⟩ := hg.rapid k w
  exact ⟨_, cf.add cg hf.toSmooth hg.toSmooth⟩

lemma Schwartz.smul (hf : Schwartz f) (a : ℝ) : Schwartz (a • f) := by
  refine ⟨hf.toSmooth.smul a, fun k w => ?_⟩
  obtain ⟨_, cf⟩ := hf.rapid k w
  exact ⟨_, cf.smul a⟩

lemma Schwartz.neg (hf : Schwartz f) : Schwartz (-f) := by simpa using hf.smul (-1)

lemma Schwartz.sub (hf : Schwartz f) (hg : Schwartz g) : Schwartz (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-! ### Compact time intervals -/

namespace Power

def Confined (a b : ℝ) (f : News) : Prop :=
  ∀ p, p 0 ∉ Icc a b → f p = 0

lemma Confined.deriv (h : Confined a b f) (hp : p 0 ∉ Icc a b) (l) :
    pds l f p = 0 := by
  have e : f =ᶠ[𝓝 p] 0 :=
    ((continuous_apply 0).tendsto p).eventually (isClosed_Icc.isOpen_compl.mem_nhds
      (show p 0 ∈ (Icc a b)ᶜ from hp)) |>.mono fun _ ht => h _ ht
  rw [e.pds_eq, pds_zero]

private lemma band_compact (a b : ℝ) : IsCompact {p ∈ cyl | p 0 ∈ Icc a b} := by
  let K := Icc a b ×ˢ sky
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq _)
  have e : {p ∈ cyl | p 0 ∈ Icc a b} = (fun x => tx x.1 x.2) '' K := by
    refine Subset.antisymm (fun p hp => ⟨(p 0, sp p), ⟨hp.2, hp.1⟩, tx_sp _⟩) ?_
    rintro _ ⟨⟨u, n⟩, ⟨hu, hn⟩, rfl⟩
    exact ⟨show rad (sp (tx u n)) = 1 by rw [sp_tx]; exact hn, hu⟩
  rw [e]
  exact hc.image (continuous_fst.tx continuous_snd)

end Power

/-- Norm continuity for smooth families with common compact time support. -/
theorem Control.eventually_confined {ι : Type*} {L : Filter ι} {F : ι → News}
    (h : ∀ p ∈ cyl, TendsCAt ∞ L F 0 p) (off : ∀ᶠ i in L, Confined a b (F i))
    (k : ℕ) (m : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, Control k m (F i) ε := by
  apply (List.finite_length_le _ k).eventually_all.mpr
  intro l _
  let H y p := ‖pds l (F y) p‖ * (1 + |p 0|) ^ (m + l.count 0)
  have on : ∀ᶠ i in L, ∀ p ∈ {p ∈ cyl | p 0 ∈ Icc a b}, H i p ≤ ε := by
    refine (band_compact a b).eventually_all fun p hp => ?_
    have hd (l : List (Fin 4)) : TendsCAt ∞ L (fun i => pds l (F i)) 0 p := by
      induction l with
      | nil => exact h p hp.1
      | cons i l ih =>
        simpa [pds_cons, Pi.zero_def] using!
          (ih.fderiv_right (m := ∞) le_rfl).clm_apply
            (tendsCAt_fixed (c := Pi.single i 1))
    have d : ContinuousAt (fun p : V 4 => 1 + |p 0|) p :=
      continuousAt_const.add (continuous_apply 0).abs.continuousAt
    have d' : ContinuousAt (fun p : V 4 => (1 + |p 0|) ^ (m + l.count 0)) p :=
      d.rpow_const (.inl (by positivity))
    exact ((hd l).tendsto.norm.mul (d'.tendsto.comp tendsto_snd)).eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [on, off] with y hy oy p hp
  by_cases ht : p 0 ∈ Icc a b
  · exact hy p ⟨hp, ht⟩
  · rw [oy.deriv ht, norm_zero, zero_mul]
    exact he.le

lemma Smooth.schwartz (h : Smooth f) (hc : CompactTime f) : Schwartz f := by
  obtain ⟨R, hR⟩ := hc
  refine ⟨h, fun k m => ?_⟩
  have lim : ∀ᶠ r : ℝ in 𝓝 0, Control k m (r • f) 1 := by
    apply Control.eventually_confined (a := -R) (b := R) _ _ _ _ zero_lt_one
    · intro p hp
      simpa [Pi.smul_def, Pi.zero_def] using
        (tendsCAt_const (tendsto_id (x := 𝓝 (0 : ℝ)))).smul (h.angular p hp).cd.tendsCAt
    · exact .of_forall fun r p hp => by
        rw [Pi.smul_apply, hR p (le_of_not_gt fun h => hp (abs_le.mp h.le)), smul_zero]
  obtain ⟨r, hr, hr'⟩ := ((lim.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have cost := hr.smul r⁻¹
  rw [inv_smul_smul₀ (ne_of_gt hr')] at cost
  exact ⟨_, cost⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News
